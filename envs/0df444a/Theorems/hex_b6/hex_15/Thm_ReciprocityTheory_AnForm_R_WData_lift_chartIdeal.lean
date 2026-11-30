-- Prove2me | Theorems.hex_b6.hex_15.Thm_ReciprocityTheory_AnForm_R_WData_lift_chartIdeal
-- name    : ReciprocityTheory.AnForm.R.WData.lift_chartIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:37.081255+00:00
-- url     : https://prove2.me/theorems/b6154031-43a4-5953-bfa6-8049e32b951a
-- title:
--   WData: lift chart Ideal
-- statement:
--   The WData construction uses the lift chart Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L207-L215

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.lift_chartIdeal (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) :
    ∀ h ∈ chartIdeal P c.1, eval (fun q => eval (w.coord c x) (w.lift c q)) h = 0 := by sorry
