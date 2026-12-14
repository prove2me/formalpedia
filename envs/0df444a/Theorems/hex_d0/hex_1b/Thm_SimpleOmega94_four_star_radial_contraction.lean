-- Prove2me | Theorems.hex_d0.hex_1b.Thm_SimpleOmega94_four_star_radial_contraction
-- name    : SimpleOmega94.four_star_radial_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T16:18:36.652793+00:00
-- url     : https://prove2.me/theorems/d01b833d-0902-5238-b81e-8763995f05eb
-- title:
--   Radial contraction and global differentiability of Q_k^a (Lemma 4.4(1))
-- statement:
--   **Lemma 4.4(1) (Radial Contraction and Global Differentiability of $Q_k^a$):**
--
--   Let $F$ be an infinite field, $X$ a spectral space over $F$ obeying coupled convexity (`hCoupled`), and $\{\mathrm{ray}_i(r) : i \in \mathrm{Fin}\,4,\, r \ge 0\}$ an $S_4$-symmetric homogeneous $4$-star glued at $O \in X$ with $d(\mathrm{ray}_i(a), \mathrm{ray}_j(b)) = a + b$ ($i \neq j$) and $|a - b|$ ($i = j$). For any $k > 2$, injective $\mathrm{idx} : \mathrm{Fin}\,k \to \mathrm{Fin}\,4$, and positive weights $a, \ell : \mathrm{Fin}\,k \to \mathbb{R}_{>0}$, let $P_A$ be the $(k + 1)$-site price on $(\mathrm{ray}_{\mathrm{idx}(0)}(a_0), \dots, \mathrm{ray}_{\mathrm{idx}(k-1)}(a_{k-1}), O)$, let $\mathrm{polyProf}(t)$ be its polynomial-multiplication profile at output site $k$, and define the Legendre conjugate
--   \[
--     Q_k^a(\ell') \;:=\; D(P_A) + \sup_{t > 0} \Bigl(\mathrm{polyProf}(t) - \sum_{i=0}^{k-1} \ell'_i t_i\Bigr).
--   \]
--   Then the directional slice $t \mapsto Q_k^a(\ell + t \cdot \mathbf{1})$ is differentiable at $t = 0$ with exact derivative
--   \[
--     \left.\frac{d}{dt}\right|_{t=0} Q_k^a(\ell + t \cdot \mathbf{1}) \;=\; -D_k(a / \ell).
--   \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Lemma 4.4(1) (Radial contraction and global differentiability of `Q_k^a`):**
Over an infinite field `F`, given a `SpectralSpace F` satisfying coupled convexity and an
`S_4`-symmetric homogeneous `4`-star glued at `O`, for every `k > 2`, injective `idx : Fin k → Fin 4`,
and positive weights `a, ℓ : Fin k → ℝ`, the Legendre-conjugate profile `Q_k^a` has derivative
`d/dt|_{t = 0} Q_k^a(ℓ + t · 1) = -D_k(a / ℓ)`. -/
theorem four_star_radial_contraction
    (F : Type) [Field F] [Infinite F]
    (X : SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (hm : 1 < m) (x : Fin d → X.carrier)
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
              (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier)
    (hray0 : ∀ i : Fin 4, ray i 0 = O)
    (hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r)
    (hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b)
    (hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|)
    (hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (k : ℕ) (hk : 2 < k) (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) :
    let P_A : Price F (k + 1) (by omega) :=
      X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ray (idx i) (a i)) O)
    let polyProf : (Fin (k + 1) → ℝ) → ℝ := fun t =>
      sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin (k + 1), j ≠ Fin.last k → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
        r = P_A.eval (polyMulKObj F (Fin.last k) (fun j => ⌊(N : ℝ) * t j⌋₊)) - P_A.scale * Real.log (N : ℝ) }
    let Q_A : (Fin k → ℝ) → ℝ := fun ℓ' =>
      P_A.scale + sSup { y : ℝ | ∃ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) ∧
        y = polyProf t - ∑ i : Fin k, ℓ' i * t i.castSucc }
    HasDerivAt (fun t : ℝ => Q_A (fun i => ℓ i + t))
      (-(X.price (by omega : 1 < k) (fun i => ray (idx i) (a i / ℓ i))).scale) 0 := by
  sorry

end SimpleOmega94
