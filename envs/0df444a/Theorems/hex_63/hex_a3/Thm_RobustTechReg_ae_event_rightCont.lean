-- Prove2me | Theorems.hex_63.hex_a3.Thm_RobustTechReg_ae_event_rightCont
-- name    : RobustTechReg.ae_event_rightCont
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:06:13.079747+00:00
-- url     : https://prove2.me/theorems/63a3d014-6ae6-5beb-a129-5ecad7fad282
-- title:
--   The augmentation of a right-continuous filtration is right-continuous
-- statement:
--   **Right-continuity of the augmented filtration.** Let $(\mathcal F_l)_{l\in\mathcal L}$ be a right-continuous filtration on $(\Omega,P)$, and let $i$ be a level approached from the right by levels of $\mathcal L$. Let $A\subseteq\Omega$ be an event such that for every level $j>i$ there is $B_j\in\mathcal F_j$ with $A=B_j$ $P$-a.s. Then there is $B\in\mathcal F_i$ with
--
--   $$
--   A=B\qquad P\text{-a.s.}
--   $$
--
--   Equivalently, the augmentation $\bar{\mathcal F}_l=\{A:\ A=B \text{ a.s. for some } B\in\mathcal F_l\}$ of a right-continuous filtration is again right-continuous. This is one of the hypotheses of the début theorem, used in the source for the début $\hat\ell=\inf\{l>\bar\ell:\varphi_l<+\infty\}\wedge L$ that precedes Corollary 1 (p. 58).
--
--   **Formalization Note** Right-continuity is `IsRightContinuous` from the mission's setting. The event $A$ need not be measurable.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, pp. 57–58 (début \hat\ell before Corollary 1); standard augmentation argument, cf. Dellacherie–Meyer, Probabilities and Potential A, IV.48

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem ae_event_rightCont {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) (P : Measure Ω)
    (i : L.Lvl) (hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, i < j ∧ (j : ℝ) < i + ε) (A : Set Ω)
    (hA : ∀ j : L.Lvl, i < j → ∃ B : Set Ω, MeasurableSet[F j] B ∧ A =ᵐ[P] B) :
    ∃ B : Set Ω, MeasurableSet[F i] B ∧ A =ᵐ[P] B := by sorry
end RobustTechReg
