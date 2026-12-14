-- Prove2me | Theorems.hex_7a.hex_7c.Thm_SimpleOmega94_frozen_tree_blowup
-- name    : SimpleOmega94.frozen_tree_blowup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:04:06.280475+00:00
-- url     : https://prove2.me/theorems/7a7c5df0-bfd2-5068-b6e2-0ebb701692f6
-- title:
--   Ultrametric Tree Radial Blow-Up and Four-Star Contradiction (Theorem 4.1 Step 2)
-- statement:
--   Let $F$ be an infinite field satisfying $\omega_F = \mathrm{matMulExp}(F) < 9/4$, and let $K = \mathrm{Frac}(\mathrm{Frac}(F[\mathrm{Option}\,\mathbb{N}])[t^{\mathbb{Q}}])$ be the Laurent field with $t$-adic valuation $\nu$, $\mathrm{Sym}(\mathrm{Option}\,\mathbb{N})$-action $\sigma_K$, and finitely supported subfield $K_0 \subset K$. Assume the convexity and embedding axioms `hBusProp` of `busemann_convexity` together with the symmetric $4$-star propagation theorem `hProp4Star` (`symmetric_four_star_propagation`, Theorem 4.5).
--
--   Then **no** ultrametric leaf space $(X, \Lambda : K_0 \to X)$ can exist satisfying shift invariance, $\mathrm{Sym}(\mathbb{N})$ invariance, the exact leaf metric $\mathrm{dist}(\Lambda_0, \Lambda_{t^q u}) = 2 \max(0, 1 - q)$, the ultrametric bound $\mathrm{dist}(\Lambda_{z_1}, \Lambda_{z_2}) \le 2 \max(0, 1 - q)$ for $q \le \nu(z_1 - z_2)$, and the $K_0$-star inequality.
--
--   This theorem formalizes Step 2 of Theorem 4.1 (`frozen_positions`) in the $\omega \ge 9/4$ proof: assembling the tree branch points $\Theta(z, \ell)$ inside $X$ and taking a radial blow-up limit produces a scale-homogeneous, $S_4$-symmetric $4$-star of scale $\le 3$, contradicting $\omega_F < 9/4$ via Theorem 4.5.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Theorem 4.1 Step 2 (Ultrametric tree `Θ` & symmetric `4`-star blow-up contradiction):**
Given an infinite field `F` with `MME.matMulExp F < 9 / 4`, the Laurent field
`K = Frac(Frac(F[Option ℕ])[t^ℚ])` with valuation `ν` and `Sym(Option ℕ)` action `σ_K`,
the convexity/embedding properties `hBusProp` (`busemann_convexity`) and symmetric `4`-star
propagation `hProp4Star` (`symmetric_four_star_propagation`), no ultrametric leaf space `(X, Λ)`
indexed by `K_0` with shift/`Sym(ℕ)` invariance, leaf metric `d(Λ_0, Λ_{t^q u}) = 2 max(0, 1 - q)`,
ultrametric upper bound, and `K_0` star inequality can exist. -/
theorem frozen_tree_blowup :
    ∀ (F : Type) [Field F] [Infinite F]
      (_hOmega : MME.matMulExp F < (9 : ℝ) / 4),
      let E := FractionRing (MvPolynomial (Option ℕ) F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : Option ℕ) : K :=
        algebraMap E K (algebraMap (MvPolynomial (Option ℕ) F) E (MvPolynomial.X u))
      let uVar (n : ℕ) : K := varU (some n)
      ∀ (ν : K → WithTop ℚ)
        (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hBusProp :
          (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
              (a b z z' : Fin d) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d k : ℕ} (hd : 1 < d)
              (w : Fin k → ℝ) (H₀ : Price F (d + 1) (by omega))
              (H_e : Fin k → Price F (d + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d, X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d,
              let a' : Fin (d + 1) := Fin.castAdd 1 a
              let b' : Fin (d + 1) := Fin.castAdd 1 b
              let y : Fin (d + 1) := Fin.last d
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d m : ℕ} (hd : 1 < d) (P : Price F d hd)
              (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
            (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
            (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
              P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
            (∀ x : Fin m → Bool, 0 ≤ μ x) →
            (∑ x : Fin m → Bool, μ x) = 1 →
            (∀ r : Fin m,
              (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
            ∀ T : MME.TensorObj F m, T.t ≠ 0 →
              P.eval (relabelObj F z T) ≤
                ∑ x : Fin m → Bool,
                  μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
          (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
          (∀ (S₀ : Type)
              (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
            (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
                (x : Fin d' → S₀) (T : MME.TensorObj F d),
              T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
              ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
                T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
          (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
            ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
              (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
              (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
        (_hProp4Star :
          ∀ (X : SpectralSpace F),
            (∀ {d m : ℕ} (hd : 1 < d), 1 < m → ∀ (x : Fin d → X.carrier)
                (a b z : Fin m → Fin d) (t : Fin m → ℝ),
              (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
              (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
                    dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
              ∀ (μ : (Fin m → Bool) → ℝ),
                (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
                (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
                ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
                  (X.price hd x).eval (relabelObj F z T) ≤
                    ∑ v : Fin m → Bool, μ v *
                      (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T)) →
            ∀ (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier),
            (∀ i : Fin 4, ray i 0 = O) →
            (∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r) →
            (∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
              dist (ray i a) (ray j b) = a + b) →
            (∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
              dist (ray i a) (ray i b) = |a - b|) →
            (∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
              (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
                (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
                  lam * (X.price hd (fun s => ray (idx s) (r s))).eval T) →
            (∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
              (idx : Fin d → Fin 4) (r : Fin d → ℝ),
              (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
                (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
                  (X.price hd (fun s => ray (idx s) (r s))).eval T) →
            (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3 →
            (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc 1)).scale = (8 : ℝ) / 3 ∧
              (9 : ℝ) / 4 ≤ MME.matMulExp F),
        let K0 : Set K :=
          { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
        let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
        ∀ (X : SpectralSpace F) (Λ : { z : K // z ∈ K0 } → X.carrier),
          (∀ (w : { z : K // z ∈ K0 }) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ K0 }) (hz_add : ∀ i, (zs i).1 + w.1 ∈ K0)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, hz_add i⟩)).eval T =
              (X.price hr (Λ ∘ zs)).eval T) →
          (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ K0 }) (hz_perm : ∀ i, σ_K (Equiv.optionCongr π) (zs i).1 ∈ K0)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X.price hr (fun i => Λ ⟨σ_K (Equiv.optionCongr π) (zs i).1, hz_perm i⟩)).eval T =
              (X.price hr (Λ ∘ zs)).eval T) →
          (∀ (h0K : (0 : K) ∈ K0) (q : ℚ) (u : ℕ) (hqu : tPow q * uVar u ∈ K0),
            dist (Λ ⟨0, h0K⟩) (Λ ⟨tPow q * uVar u, hqu⟩) = 2 * max 0 (1 - (q : ℝ))) →
          (∀ (z₁ z₂ : { z : K // z ∈ K0 }) (q : ℚ), (q : WithTop ℚ) ≤ ν (z₁.1 - z₂.1) →
            dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))) →
          (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
            ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
              (∀ i, a i ∈ K0 ∧ b_dir i ∈ K0) →
              (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
              0 < r_inf →
              ∀ (u : ℕ), u ∉ S_var →
              let evalΛ (c : K) (hc : ∀ i, a i + b_dir i * c ∈ K0) : ℝ :=
                (X.price hr (fun i => Λ ⟨a i + b_dir i * c, hc i⟩)).eval T
              ∀ (hu_K : ∀ i, a i + b_dir i * uVar u ∈ K0)
                (hinf_K : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ K0),
                (∀ c : K, c ∈ O0 → ∀ hc_K : ∀ i, a i + b_dir i * c ∈ K0,
                  evalΛ c hc_K ≤ evalΛ (uVar u) hu_K) ∧
                evalΛ (uVar u) hu_K ≤ evalΛ (tPow (-r_inf) * uVar u) hinf_K ∧
                (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                  (∀ j, c j ∈ O0) →
                  (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                  (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                  (∀ j, 0 < r_j j) →
                  ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ K0,
                    ∑ j : Fin k, (evalΛ (uVar u) hu_K - evalΛ (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                      (evalΛ (tPow (-r_inf) * uVar u) hinf_K - evalΛ (uVar u) hu_K) / (r_inf : ℝ))) →
          False := by
  sorry

end SimpleOmega94
