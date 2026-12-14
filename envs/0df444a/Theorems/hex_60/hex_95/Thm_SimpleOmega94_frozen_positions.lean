-- Prove2me | Theorems.hex_60.hex_95.Thm_SimpleOmega94_frozen_positions
-- name    : SimpleOmega94.frozen_positions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:06:59.210958+00:00
-- url     : https://prove2.me/theorems/60955597-844d-5ea8-a0c2-9f63710f3992
-- title:
--   Synchronisation and Frozen Positions for Polynomial Tensor Families (Theorem 4.1)
-- statement:
--   Let $F$ be an algebraically closed field satisfying $\omega_F = \mathrm{matMulExp}(F) < 9/4$, and assume the Busemann convexity and embedding properties `hBusProp` of `busemann_convexity` (Proposition 3.2) together with symmetric $4$-star propagation `hProp4Star` (`symmetric_four_star_propagation`, Theorem 4.5).
--
--   Fix $k \ge 2$, a positive-scale price $H : \mathrm{ScalePrice}\,F\,k$, a finite index set $\iota$, dimensions $n : \iota \to \mathrm{Fin}(k + 1) \to \mathbb{N}$, polynomial coordinate-tensor families $U_i(s)$ ($i \in \iota$) on $k + 1$ sites, a cofinite subset $\Omega \subseteq F$, and real upper bounds $h_{\mathrm{bd}} : \iota \to \mathbb{R}$. Write $T_i(s)$ for the coordinate tensor obtained by evaluating $U_i$ at $s \in F$. Suppose that for every nonempty list $l = [i_1, \dots, i_r]$ in $\iota$ and every parameter $s \in \Omega$ at which all $T_{i_m}(s) \neq 0$, the lower-extension functional obeys
--
--   $$
--   \beta_H\!\left(\bigotimes_{m=1}^{r} T_{i_m}(s)\right) \;\le\; \sum_{m=1}^{r} h_{\mathrm{bd}}(i_m).
--   $$
--
--   Then there exists a **single frozen** price extension $P_{\mathrm{ext}} : \mathrm{Price}\,F\,(k + 1)$ of $H$ with the same scale $P_{\mathrm{ext}}.\mathrm{scale} = H.\mathrm{scale}$ such that for every $i \in \iota$ and every $s \in \Omega$ with $T_i(s) \neq 0$,
--
--   $$
--   P_{\mathrm{ext}}\bigl(T_i(s)\bigr) \;\le\; h_{\mathrm{bd}}(i).
--   $$
--
--   This is **Theorem 4.1 (Synchronisation / Frozen Positions)** of the $\omega \ge 9/4$ proof — the culminating theorem of Section 4. It eliminates parameter dependence from polynomial families of coordinate tensors, supplying the exact synchronization input `hSync` required by Theorem 5.2 and Corollary 5.3 (`cauchy_l2_and_l1_energy`).

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Theorem 4.1 (Synchronisation / frozen positions, Section 4.1 Lemma 4.2(2) & Section 4.3):**
Over an algebraically closed field `F` with `MME.matMulExp F < 9 / 4`, assuming the convexity /
embedding properties of `busemann_convexity` (Proposition 3.2) and symmetric `4`-star propagation
(`symmetric_four_star_propagation`, Theorem 4.5), every finite polynomial family of coordinate
tensors on `k + 1` sites whose fixed-parameter Kronecker products satisfy the lower-extension
bounds on a cofinite set `Ω ⊆ F` admits a single frozen scale-`H.scale` extension `P_ext` of `H`
uniformly bounding all `T i s` (`s ∈ Ω`, `(T i s).t ≠ 0`). -/
theorem frozen_positions
    (F : Type) [Field F] [IsAlgClosed F]
    (hOmega : MME.matMulExp F < (9 : ℝ) / 4)
    (hBusProp :
      -- (0) Unique segment points
      (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
          (a b z z' : Fin d) (t : ℝ),
        0 ≤ t → t ≤ 1 →
        P.dist a z = t * P.dist a b →
        P.dist z b = (1 - t) * P.dist a b →
        P.dist a z' = t * P.dist a b →
        P.dist z' b = (1 - t) * P.dist a b →
        P.dist z z' = 0) ∧
      -- (1) Segment-point persistence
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
      -- (2a) Coupled convexity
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
      -- (2b) Busemann convexity in every `SpectralSpace F`
      (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
        0 ≤ t → t ≤ 1 →
        dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
      -- (2c-i) Embedding any compatible price system into a complete geodesic `SpectralSpace F`
      (∀ (S₀ : Type)
          (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
        (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
            (x : Fin d' → S₀) (T : MME.TensorObj F d),
          T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
        ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
          ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
            T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
      -- (2c-ii) Embedding any finite price `P : Price F d hd` into a complete geodesic `SpectralSpace F`
      (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
        ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
          (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
          (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
    (hProp4Star :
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
          (9 : ℝ) / 4 ≤ MME.matMulExp F) :
    ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i := by
  sorry

end SimpleOmega94
