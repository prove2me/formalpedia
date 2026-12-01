-- Prove2me | Theorems.hex_64.hex_39.Thm_ChanceStateCtrl_PDE_veryWeakHarmonic_eq_zero
-- name    : ChanceStateCtrl.PDE.veryWeakHarmonic_eq_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:02:35.882145+00:00
-- url     : https://prove2.me/theorems/6439cfdb-1e09-5372-b961-a399a5cac5a1
-- title:
--   Weak maximum principle: a very weakly harmonic function continuous on $\bar D$ and zero on $\partial D$ vanishes
-- statement:
--   Let $D\subseteq\mathbb R^d$ with $d\ge 1$ be open and bounded, and let $y$ be a real function that is continuous on the closure $\bar D$ and vanishes on the boundary $\partial D$. Suppose that $y$ is *very weakly harmonic* in $D$, that is,
--   $$\int_D y(x)\,\Delta\varphi(x)\,dx=0\qquad\text{for every }\varphi\in C_c^\infty(D),$$
--   where $\Delta\varphi=\sum_{i=1}^d\partial_i^2\varphi$. Then
--   $$y(x)=0\qquad\text{for all }x\in\bar D.$$
--
--   This is the weak maximum principle for the Laplacian in its distributional form: a function continuous up to the boundary that is harmonic in the sense of distributions is determined by its boundary values. Applied to the difference of two weak solutions of $-\Delta y=F$, $y=0$ on $\partial D$, it gives the uniqueness of the solution $y\in H^1_0(D)\cap\mathcal C(\bar D)$ asserted in Lemma 1.2 and Lemma 3.6 of Geiersbach and Henrion. No regularity of $\partial D$ (such as class S) is needed.
--
--   **Formalization Note** $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`; test functions are `HunterPDE.Shared.IsTestFunction D` and $\partial_i$ is `HunterPDE.Shared.partialDeriv` (the Fréchet derivative applied to the $i$-th unit vector), so $\Delta\varphi$ is written as `∑ i, partialDeriv (partialDeriv φ i) i`.
-- source:
--   Classical weak maximum principle for the Laplacian (Gilbarg–Trudinger, Elliptic Partial Differential Equations of Second Order, Springer, §2.2, Theorem 2.2) in distributional form via mollification (Weyl's lemma); used for the uniqueness in Geiersbach & Henrion, arXiv:2306.03965v2, p. 3, Lemma 1.2 and p. 20, Lemma 3.6

import Mathlib
import Definitions.hex_67.hex_33.Def_HunterPDE_Shared_WeakDeriv

open MeasureTheory

namespace ChanceStateCtrl.PDE

/-- A function continuous on `D̄`, vanishing on `∂D` and very weakly harmonic in `D`
(`∫_D y Δφ = 0` for all `φ ∈ C_c^∞(D)`) vanishes on `D̄`. -/
theorem veryWeakHarmonic_eq_zero {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D) {y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hyc : ContinuousOn y (closure D)) (hy0 : ∀ x ∈ frontier D, y x = 0)
    (hharm : ∀ φ, HunterPDE.Shared.IsTestFunction D φ →
      ∫ x in D, y x * ∑ i, HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x
        = 0) :
    ∀ x ∈ closure D, y x = 0 := by sorry

end ChanceStateCtrl.PDE
