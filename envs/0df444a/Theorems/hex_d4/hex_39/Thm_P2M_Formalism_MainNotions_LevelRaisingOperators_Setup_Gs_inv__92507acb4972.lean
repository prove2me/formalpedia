-- Prove2me | Theorems.hex_d4.hex_39.Thm_P2M_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv__92507acb4972
-- name    : P2M_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv__92507acb4972
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:11.316588+00:00
-- url     : https://prove2.me/theorems/d43988e1-1e42-52cc-930c-40aa32aa39d6
-- title:
--   P2 M Formalism Main Notions Level Raising Operators Setup Gs inv  92507acb4972: P2 M Formalism Main Notions Level Raising Operators Setup Gs inv  92507acb4972
-- statement:
--   The P2 M Formalism Main Notions Level Raising Operators Setup Gs inv  92507acb4972 construction uses the P2 M Formalism Main Notions Level Raising Operators Setup Gs inv  92507acb4972 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1180-L1181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1180-L1181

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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
open Formalism.FourierDecayAlt.R

theorem P2M_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv__92507acb4972 (s : ℂ) : S.Gs (-s) * S.Gs s = 1 := by sorry

alias «Formalism».«MainNotions».«LevelRaisingOperators».«Setup».«Gs_inv'» := P2M_Formalism_MainNotions_LevelRaisingOperators_Setup_Gs_inv__92507acb4972
