-- Prove2me | Theorems.hex_a4.hex_c9.Thm_hasDerivWithinAt_curv
-- name    : hasDerivWithinAt_curv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:58.735581+00:00
-- url     : https://prove2.me/theorems/a4c99374-a94a-5411-8729-5846c772d96e
-- title:
--   has Deriv Within At curv: has Deriv Within At curv
-- statement:
--   The has Deriv Within At curv construction uses the has Deriv Within At curv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L705-L748
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L705-L748

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem hasDerivWithinAt_curv (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) :
    HasDerivWithinAt (fun t => star (holW G k r t) * coefOf k (dRad G r t) * holW G k r t)
      (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t +
        (I * k ^ 2 / 2) • (((jac G r t : ℝ) : ℂ) • (star (holW G k r t) * projE0 * holW G k r t)))
      (Icc 0 (2 * π)) t := by sorry
