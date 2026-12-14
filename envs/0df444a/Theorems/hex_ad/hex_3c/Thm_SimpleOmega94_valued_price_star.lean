-- Prove2me | Theorems.hex_ad.hex_3c.Thm_SimpleOmega94_valued_price_star
-- name    : SimpleOmega94.valued_price_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:36:23.516005+00:00
-- url     : https://prove2.me/theorems/ad3c95bd-0b76-517f-b6a9-e7c6bd64ff99
-- title:
--   Valued-price F-closure reduction and Hermite star inequality (Lemma 4.2(1) helper)
-- statement:
--   Let $F$ be an infinite field, let $\mathcal{U}$ be an infinite set of indeterminates, let $K$ be a field with an embedding $F \hookrightarrow K$, a $\mathbb{Q} \cup \{\infty\}$-valued valuation $\nu$ (ring of integers $\mathcal{O} = \{\nu \ge 0\}$), distinguished elements $t^q \in K$ ($\nu(t^q) = q$) and $u \in K$ ($\nu(u) = 0$) for $u \in \mathcal{U}$, a valuation-preserving $\operatorname{Sym}(\mathcal{U})$-action $\sigma_K$ with finite variable support, and a $\operatorname{Sym}(\mathcal{U})$-invariant valued price $p$ of scale $D > 0$ on $d \ge 2$ sites over $K$.
--
--   Prove the abstract valued-price $F$-closure reduction and general-$m$ star inequality (Parts (5)–(6) of Lemma 4.2(1)):
--   1. **$F$-closure reduction:** For every nonzero $(d + m)$-site coordinate tensor $c$ over $K$, the $\mathcal{O}$-closure extension functional $\beta_p(c)$ equals the $F$-closure supremum $\beta_p^F(c)$ and obeys $-\nu(c_{\mathrm{idx}}) \le \beta_p(c)$ (and $\beta_p(c) \le D \sum_{i < d} \ln(\dim_i)$ when $c$ has entries in $\mathcal{O}$).
--   2. **Star inequality:** For any nonzero polynomial tensor family $T(c) = \sum_{\ell=0}^{\deg} c^\ell T_\ell$ over $K$ on $d + m$ sites supported on finitely many variables $S_{\mathrm{var}} \subset \mathcal{U}$, putting $P(c) := \beta_p(T(c))$: the generic value $P_* := P(u)$ is constant over fresh $u \notin S_{\mathrm{var}}$, satisfies $P(c) \le P_* = \sup_{a \in F} P(a)$ for all $c \in \mathcal{O}$ and $P_* \le P(t^{-r_\infty} u) \le P_* + \deg \cdot r_\infty$, and for any $c_1, \dots, c_k \in \mathcal{O}$ supported on $S_{\mathrm{var}}$ with $\nu(c_i - c_j) = 0$ ($i \neq j$), positive $r_1, \dots, r_k, r_\infty \in \mathbb{Q}_{>0}$, and fresh $u \notin S_{\mathrm{var}}$,
--   \[
--     \sum_{j=1}^k \frac{P_* - P(c_j + t^{r_j} u)}{r_j} \;\le\; \frac{P(t^{-r_\infty} u) - P_*}{r_\infty} \;\le\; \deg.
--   \]

import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Valued-price `β_p` reduction and star inequality (abstract helper for Lemma 4.2(1)):**
For any infinite field `F`, infinite variable index type `U_idx`, field `K` with embedding
`ι : F →+* K`, power map `tPow : ℚ → K`, variable map `varU : U_idx → K`, valuation
`ν : K → WithTop ℚ` with valuation ring `O`, `Sym(U_idx)` action `σ_K`, and `σ_K`-invariant
scale-`D` valued price `p` on `d ≥ 2` sites over `K`:
1. `F`-valued closures suffice for `β_p` (`β_p = β_p^F`), together with the closure lower bound,
   entry valuation lower bound, and `O`-rank upper bound.
2. Every nonzero polynomial tensor family `T(c) = ∑_{ℓ=0}^{deg} c^ℓ T_ℓ` supported on a finite
   variable set `S_var` obeys constancy on fresh variables, the `O`-maximum principle, the
   `F`-supremum formula, the outer bound `P_* ≤ P(t^{-r_∞} u) ≤ P_* + deg * r_∞`, and the
   star inequality `∑_{j=1}^k (P_* - P(c_j + t^{r_j} u)) / r_j ≤ (P(t^{-r_∞} u) - P_*) / r_∞ ≤ deg`. -/
theorem valued_price_star :
    ∀ (F : Type) [Field F] [Infinite F]
      (U_idx : Type) [Infinite U_idx]
      (K : Type) [Field K]
      (ι : F →+* K)
      (tPow : ℚ → K)
      (varU : U_idx → K)
      {d : ℕ} (_ : 1 < d)
      (D : ℝ) (_ : 0 < D)
      (ν : K → WithTop ℚ)
      (σ_K : Equiv.Perm U_idx → (K ≃+* K))
      (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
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
          let ξ := fun j i => ι (ξ₀ j i)
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      -- Valuation & power/variable axioms
      (ν 0 = ⊤ ∧
        (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
        (∀ x y : K, ν (x * y) = ν x + ν y) ∧
        (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
        (∀ x : K, ν (-x) = ν x) ∧
        (∀ q : ℚ, ν (tPow q) = ↑q) ∧
        (tPow 0 = 1) ∧
        (∀ q₁ q₂ : ℚ, tPow q₁ * tPow q₂ = tPow (q₁ + q₂)) ∧
        (∀ a : F, a ≠ 0 → ν (ι a) = 0) ∧
        (∀ u : U_idx, ν (varU u) = 0) ∧
        (∀ u₁ u₂ : U_idx, u₁ ≠ u₂ → ν (varU u₁ - varU u₂) = 0)) →
      -- `Sym(U_idx)` action axioms
      ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (ι a) = ι a) ∧
        (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
        (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
        (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
        (σ_K 1 = RingEquiv.refl K) ∧
        (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
        (∀ π : Equiv.Perm U_idx, ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
          p n (fun idx => σ_K π (c idx)) = p n c)) →
      -- Valued-price axioms for `p`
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
          p n (fun idx => a * c idx) = p n c - (q : ℝ))) →
      -- Conclusion: Parts (5) and (6) of `laurent_lift_and_star`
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
              (∃ idx, Teval (ι a) idx ≠ 0) ∧
              r = P (ι a) }) ∧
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
