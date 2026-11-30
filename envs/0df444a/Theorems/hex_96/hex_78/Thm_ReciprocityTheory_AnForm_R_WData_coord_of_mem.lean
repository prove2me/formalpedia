-- Prove2me | Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
-- name    : ReciprocityTheory.AnForm.R.WData.coord_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:03:41.981904+00:00
-- url     : https://prove2.me/theorems/96783f8a-91f2-4536-b80f-da1730c5dd0c
-- title:
--   WData: coord of mem
-- statement:
--   The WData construction uses the coord of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/LiftChartIdeal.lean#L37-L39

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

theorem ReciprocityTheory.AnForm.R.WData.coord_of_mem (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) :
    w.coord c x = (w.pres c.1 c.2).coord x.1 hx := by sorry
