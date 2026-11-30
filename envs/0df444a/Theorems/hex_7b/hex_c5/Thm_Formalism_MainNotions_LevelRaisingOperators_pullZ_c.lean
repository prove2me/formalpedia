-- Prove2me | Theorems.hex_7b.hex_c5.Thm_Formalism_MainNotions_LevelRaisingOperators_pullZ_c
-- name    : Formalism.MainNotions.LevelRaisingOperators.pullZ_c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:28.992379+00:00
-- url     : https://prove2.me/theorems/7bc570e2-34a4-506b-a0fe-b30511edd45d
-- title:
--   Level Raising Operators: pull Z c
-- statement:
--   The Level Raising Operators construction uses the pull Z c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1700-L1707
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1700-L1707

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR Formalism.MainNotions.S.TopsChoicePartA

theorem Formalism.MainNotions.LevelRaisingOperators.pullZ_c {r : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : (Fin 1 → ℂ) → F)
    {x : Fin (r + 1) → ℂ} (hd : DifferentiableAt ℝ (pullZ (r := r) e) x) (a : Fin r) (v : ℂ) :
    fderiv ℝ (pullZ (r := r) e) x (Pi.single a.castSucc v) = 0 := by sorry
