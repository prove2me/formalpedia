-- Prove2me | Theorems.hex_97.hex_40.Thm_GlobalTheory_Mean4O_Man_int_eq
-- name    : GlobalTheory.Mean4O.Man.int_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:59.047117+00:00
-- url     : https://prove2.me/theorems/97407ceb-bcae-5b00-9026-f8278598e554
-- title:
--   Man: int eq
-- statement:
--   The Man construction uses the int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L108-L110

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
open GlobalTheory.Mean4O.Man
variable {e : ℕ} (M : Man e)

theorem GlobalTheory.Mean4O.Man.int_eq (P : Fin e → M.Pot) (u : M.Fun) :
    M.int P u = (∑ σ, mInt (M.A σ) (fun i => P i σ) (u σ)) / ((M.n : ℝ) + 1) := by sorry
