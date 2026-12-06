-- Prove2me | Theorems.hex_5c.hex_c4.Thm_GlobalTheory_T_equalWords_nonGeneric_estimates_chain
-- name    : GlobalTheory.T.equalWords_nonGeneric_estimates_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:14:55.725379+00:00
-- url     : https://prove2.me/theorems/5cc45dc6-f926-5922-b00d-6df0cb3731a1
-- title:
--   T: equal Words non Generic estimates chain
-- statement:
--   The T construction uses the equal Words non Generic estimates chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqualWordsNonGenericEstimatesChainStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqualWordsNonGenericEstimatesChainStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordsNonGenericEstimatesChain
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_13.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordsNonGenericEstimatesChainStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.equalWords_nonGeneric_estimates_chain : PN.NGChain ∧ StepClassG ∧ StepPointsG ∧ StepNormOneG ∧ TieOfCtx ∧ StepPinExists ∧ StepTermVanishG ∧ Formalism.L2.SG.NGVanish.FormNGC ∧ (Formalism.L2.SG.Pf.MainEqFam.StepFamG → StepLocGenPinnedG) := by sorry
