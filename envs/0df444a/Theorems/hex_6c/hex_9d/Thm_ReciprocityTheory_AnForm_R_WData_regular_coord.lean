-- Prove2me | Theorems.hex_6c.hex_9d.Thm_ReciprocityTheory_AnForm_R_WData_regular_coord
-- name    : ReciprocityTheory.AnForm.R.WData.regular_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:11.524833+00:00
-- url     : https://prove2.me/theorems/6c9d907a-9931-5f3f-9b95-8d409eb4780c
-- title:
--   WData: regular coord
-- statement:
--   The WData construction uses the regular coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L247-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L247-L250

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

theorem ReciprocityTheory.AnForm.R.WData.regular_coord (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) :
    IsRegularLocalRing (locRing (w.pres c.1 c.2).K (w.coord c x)) := by sorry
