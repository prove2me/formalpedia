-- Prove2me | Theorems.hex_66.hex_9b.Thm_SimpleOmega94_laurent_lift_and_star
-- name    : SimpleOmega94.laurent_lift_and_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:57:27.814333+00:00
-- url     : https://prove2.me/theorems/669b6cfd-8cae-56a8-9c74-8946fd561c7f
-- title:
--   Laurent lift and star inequality for valued prices (Lemma 4.2(1))
-- statement:
--   Let $F$ be an infinite field, let $\mathcal{U}$ be an infinite set of indeterminates, put $E := \operatorname{Frac}(F[\mathcal{U}])$, $R := E[t^{\mathbb{Q}}]$, and $K := \operatorname{Frac}(R)$, and let $H$ be a positive-scale price of scale $D > 0$ on $d \ge 2$ sites over $F$. Prove the Laurent lift and star inequality (Lemma 4.2(1)):
--
--   There exist an extended scale-$D$ price $H_E$ on $E$, the $t$-adic valuation $\nu : K \to \mathbb{Q} \cup \{\infty\}$ with valuation ring $\mathcal{O} = \{\nu \ge 0\}$, a $\operatorname{Sym}(\mathcal{U})$-action $\sigma_K$ on $K$ fixing $F$ and $t^{\mathbb{Q}}$ and preserving $\nu$, and a $\operatorname{Sym}(\mathcal{U})$-invariant valued price $p$ of scale $D$ on coordinate tensors over $K$ satisfying:
--   1. **Extension to $E$:** $H_E$ agrees with $H$ on $F$-tensors and satisfies $H_E(A) = \sup_{a : \mathcal{U} \to F} H(A(a))$ on nonzero polynomial tensors over $F[\mathcal{U}]$.
--   2. **Valued-price axioms and Laurent formula:** $p$ is $\mathcal{O}$-restriction monotone, $\otimes$-additive, direct-sum additive ($p(X \oplus Y) = D \ln(e^{p(X)/D} + e^{p(Y)/D})$), normalized on diagonals ($p(\Delta_d(q)) = D \ln q$), valuation-scaled ($p(a X) = p(X) - \nu(a)$), agrees with $H_E$ on $E$-tensors, and obeys
--   \[
--     p(T) \;=\; \lim_{m \to \infty} \frac{1}{m} \max_{j \in \mathbb{Q}} \bigl(H_E([t^j] T^{\otimes m}) - j\bigr)
--   \]
--   on nonzero $E[t^{\mathbb{Q}}]$-tensors (in particular, $H_E(T|_{t=1}) \le p(T) + M_0$ when $\operatorname{supp}_t(T) \subseteq (-\infty, M_0]$).
--   3. **$F$-closure reduction:** On $(d + m)$-site coordinate tensors, the valued-price extension functional $\beta_p(T) = \sup_{n, \xi \in \mathcal{O}} \frac{1}{n} p(\xi(T^{\otimes n}))$ is attained over $F$-valued closures alone ($\beta_p = \beta_p^F$).
--   4. **Star inequality:** For any nonzero polynomial tensor family $T(c) = \sum_{\ell=0}^{\deg} c^\ell T_\ell$ over $K$ supported on finitely many variables $S_{\mathrm{var}} \subset \mathcal{U}$, putting $P(c) := \beta_p(T(c))$: the generic value $P_* := P(u)$ is constant over fresh $u \notin S_{\mathrm{var}}$, $P(c) \le P_* = \sup_{a \in F} P(a)$ for $c \in \mathcal{O}$, and for any $c_1, \dots, c_k \in \mathcal{O}$ supported on $S_{\mathrm{var}}$ with $\nu(c_i - c_j) = 0$ ($i \neq j$), positive $r_1, \dots, r_k, r_\infty \in \mathbb{Q}_{>0}$, and fresh $u \notin S_{\mathrm{var}}$,
--   \[
--     \sum_{j=1}^k \frac{P_* - P(c_j + t^{r_j} u)}{r_j} \;\le\; \frac{P(t^{-r_\infty} u) - P_*}{r_\infty} \;\le\; \deg.
--   \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Topology.Basic

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Laurent lift and star inequality (Section 4.1, Lemma 4.2(1)):**
Given an infinite field `F`, an infinite variable index type `U_idx`, and a positive-scale price
`H` of scale `D` on `d ≥ 2` sites over `F`, with `E := Frac(F[U_idx])`, `R := E[t^ℚ]`,
and `K := Frac(R)`:
1. `H` extends to a scale-`D` price `H_E` on `E` agreeing with `H` on `F`-tensors and
   satisfying `H_E(A) = sSup_{a : U_idx → F} H(A(a))` on nonzero polynomial tensors.
2. `K` carries the `t`-adic valuation `ν : K → WithTop ℚ` with valuation ring
   `O = {x | 0 ≤ ν x}` and the `Sym(U_idx)` action `σ_K` preserving `ν`, fixing `F` and `t^ℚ`,
   and having finite variable support on every element of `K`.
3. `H_E` lifts to a `Sym(U_idx)`-invariant valued price `p` on coordinate tensors over `K`
   satisfying `O`-restriction monotonicity, Kronecker additivity, direct-sum additivity,
   diagonal normalization, valuation scaling `p(a • T) = p(T) - ν(a)`, agreement with `H_E`
   on `E`-tensors, and the Laurent limit formula (and single-coefficient bound) on `R`-tensors.
4. For the valued-price extension functional `β_p` on `(d + m)`-site coordinate tensors over
   `K`, `F`-valued closures suffice (`β_p = β_p^F`), and every nonzero polynomial family
   `T(c) = ∑_{ℓ=0}^{deg} c^ℓ T_ℓ` supported on a finite variable set `S_var` obeys the
   generic-value formula `P_* = sup_{a ∈ F} P(a)`, the `O`-maximum principle `P(c) ≤ P_*`,
   the outer bound `P_* ≤ P(t^{-r_∞} u) ≤ P_* + deg * r_∞`, and the star inequality
   `∑_{j=1}^k (P_* - P(c_j + t^{r_j} u)) / r_j ≤ (P(t^{-r_∞} u) - P_*) / r_∞ ≤ deg`. -/
theorem laurent_lift_and_star :
    ∀ (F : Type) [Field F] [Infinite F] (U_idx : Type) [Infinite U_idx]
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd),
      let E := FractionRing (MvPolynomial U_idx F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let D : ℝ := H.scale
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : U_idx) : K :=
        algebraMap E K (algebraMap (MvPolynomial U_idx F) E (MvPolynomial.X u))
      let kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
          (∀ s, Fin (n₁ s * n₂ s)) → A :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {n₁ n₂ : Fin d → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
          else 0
      let diagCoord (q : ℕ) : (∀ _ : Fin d, Fin q) → K :=
        fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0
      let closeCoord {m : ℕ} {dims : Fin (d + m) → ℕ}
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K) :
          (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      ∃ (H_E : ScalePrice E d hd)
        (ν : K → WithTop ℚ)
        (σ_K : Equiv.Perm U_idx → (K ≃+* K))
        (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
        let betaP {m : ℕ} (dims : Fin (d + m) → ℕ)
            (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
          sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
            (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
            (∀ j i, ξ j i ∈ O) ∧
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
            r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                  (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
        let betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
            (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
          sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
            (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
            let ξ := fun j i => algebraMap F K (ξ₀ j i)
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
            r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                  (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
        -- (1) Extended price `H_E` on `E`
        (H_E.scale = D ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E) (coordTensor E n (fun idx => algebraMap F E (c idx))) =
              Price.eval (some H) (coordTensor F n c)) ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E)
              (coordTensor E n (fun idx => algebraMap (MvPolynomial U_idx F) E (c idx))) =
              sSup { r : ℝ | ∃ a : U_idx → F,
                (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
                r = Price.eval (some H)
                      (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) })) ∧
        -- (2) Valuation `ν` on `K`
        (ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : U_idx, ν (varU u) = 0)) ∧
        -- (3) `Sym(U_idx)` action `σ_K` on `K`
        ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
            p n (fun idx => σ_K π (c idx)) = p n c) ∧
          (∀ x : K, ∃ S : Finset U_idx,
            ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → σ_K π x = x)) ∧
        -- (4) Valued-price axioms for `p`
        ((∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) →
            (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
              (∀ s i j, M s i j ∈ O) ∧
              ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
            p n₁ c₁ ≤ p n₂ c₂) ∧
          (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
            p (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂) ∧
          (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
            p (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
              D * Real.log (Real.exp (p n₁ c₁ / D) + Real.exp (p n₂ c₂ / D))) ∧
          (∀ q : ℕ, 0 < q → p (fun _ => q) (diagCoord q) = D * Real.log (q : ℝ)) ∧
          (∀ (a : K) (q : ℚ), ν a = ↑q →
            ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
            p n (fun idx => a * c idx) = p n c - (q : ℝ)) ∧
          (∀ (n : Fin d → ℕ) (c_E : (∀ s, Fin (n s)) → E), (∃ idx, c_E idx ≠ 0) →
            p n (fun idx => algebraMap E K (c_E idx)) =
              Price.eval (some H_E) (coordTensor E n c_E)) ∧
          (∀ (n : Fin d → ℕ) (c_R : (∀ s, Fin (n s)) → R), (∃ idx, c_R idx ≠ 0) →
            Tendsto
              (fun m : ℕ =>
                sSup { r : ℝ | ∃ j : ℚ,
                  (∃ idx, (kronPowCoord c_R m idx).coeff j ≠ 0) ∧
                  r = Price.eval (some H_E)
                        (coordTensor E (fun s => n s ^ m)
                          (fun idx => (kronPowCoord c_R m idx).coeff j)) - (j : ℝ) } / (m : ℝ))
              atTop (𝓝 (p n (fun idx => algebraMap R K (c_R idx)))) ∧
            ∀ M₀ : ℚ,
              (∀ idx, ∀ j ∈ (c_R idx).coeff.support, j ≤ M₀) →
              let c_eval1 : (∀ s, Fin (n s)) → E := fun idx => (c_R idx).coeff.sum (fun _ e => e)
              (∃ idx, c_eval1 idx ≠ 0) →
              Price.eval (some H_E) (coordTensor E n c_eval1) ≤
                p n (fun idx => algebraMap R K (c_R idx)) + (M₀ : ℝ))) ∧
        -- (5) `F`-closure reduction and bounds for `β_p`
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) →
          betaP dims c = betaPF dims c ∧
          (∀ (n_pow : ℕ), 0 < n_pow →
            ∀ (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
            (∀ j i, ξ j i ∈ O) →
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) →
            p (fun i => dims (Fin.castAdd m i) ^ n_pow)
              (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) ≤ betaP dims c) ∧
          (∀ idx (q : ℚ), ν (c idx) = ↑q → -(q : ℝ) ≤ betaP dims c) ∧
          ((∀ idx, c idx ∈ O) →
            betaP dims c ≤ D * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ))) ∧
        -- (6) Star inequality (eq. (eq:star))
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
            (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
            (S_var : Finset U_idx),
          (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
          (∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
          let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
            fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
          let P (c : K) : ℝ := betaP dims (Teval c)
          (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
          (∀ u : U_idx, u ∉ S_var →
            (∃ idx, Teval (varU u) idx ≠ 0) ∧
            (∀ c : K, c ∈ O → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
            P (varU u) =
              sSup { r : ℝ | ∃ a : F,
                (∃ idx, Teval (algebraMap F K a) idx ≠ 0) ∧
                r = P (algebraMap F K a) }) ∧
          (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
            (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
            P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
            P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
          (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : U_idx),
            u ∉ S_var →
            (∀ j : Fin k, c j ∈ O) →
            (∀ j : Fin k, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
            (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
            (∀ j : Fin k, 0 < r j) →
            0 < r_inf →
            (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
            ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
              (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
            (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ))) := by
  sorry

end SimpleOmega94
