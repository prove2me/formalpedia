-- Prove2me | Theorems.hex_4f.hex_ec.Thm_GlobalTheory_Mean4O_Real0_Pts_mean_le
-- name    : GlobalTheory.Mean4O.Real0.Pts.mean_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:31.904219+00:00
-- url     : https://prove2.me/theorems/4fec2aa0-098b-5ff2-95cc-01fcadb113dd
-- title:
--   Pts: mean le
-- statement:
--   The Pts construction uses the mean le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L313-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L313-L316

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] Man.top Man.cpt Man.t2 Man.ne
attribute [instance] Calc.grp Calc.mod
variable {D : D7} (Y : ShimX D.what₂.Tau)
variable {Y} (T : Real0 Y) (A : SlopeTestRemainingChoices Y)
variable (H : Ht Y)
variable {T} (P : T.Pts)

theorem GlobalTheory.Mean4O.Real0.Pts.mean_le {c : Y.Comp} {y : Y.Pt} {g g' : (T.M c).Fun}
    (h : ∀ σ i, g σ (P.conj c y σ i) ≤ g' σ (P.conj c y σ i)) : P.mean c y g ≤ P.mean c y g' := by sorry
