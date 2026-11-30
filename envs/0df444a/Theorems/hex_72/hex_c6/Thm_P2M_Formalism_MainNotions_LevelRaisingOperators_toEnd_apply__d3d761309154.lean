-- Prove2me | Theorems.hex_72.hex_c6.Thm_P2M_Formalism_MainNotions_LevelRaisingOperators_toEnd_apply__d3d761309154
-- name    : P2M_Formalism_MainNotions_LevelRaisingOperators_toEnd_apply__d3d761309154
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:11.021023+00:00
-- url     : https://prove2.me/theorems/72c6b1ea-8c74-51f4-9344-5e2deba7c005
-- title:
--   P2 M Formalism Main Notions Level Raising Operators to End apply  d3d761309154: P2 M Formalism Main Notions Level Raising Operators to End apply  d3d761309154
-- statement:
--   The P2 M Formalism Main Notions Level Raising Operators to End apply  d3d761309154 construction uses the P2 M Formalism Main Notions Level Raising Operators to End apply  d3d761309154 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L59-L62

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
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {U : Set (Fin m → ℂ)}

theorem P2M_Formalism_MainNotions_LevelRaisingOperators_toEnd_apply__d3d761309154 {O : Op m E} (h : GoodOp U O) (φ : SmU U E) (g : (Fin m → ℂ) → E)
    (hg : ∀ x ∈ U, g x = φ.1 x) {x : Fin m → ℂ} (hx : x ∈ U) :
    (toEnd U O φ).1 x = O g x := by sorry

alias «Formalism».«MainNotions».«LevelRaisingOperators».«toEnd_apply'» := P2M_Formalism_MainNotions_LevelRaisingOperators_toEnd_apply__d3d761309154
