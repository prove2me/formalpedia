-- Prove2me | Theorems.hex_68.hex_e6.Thm_GlobalTheory_Chain_LiftConv_liftInteg_of_cuspRapidDecay
-- name    : GlobalTheory.Chain.LiftConv.liftInteg_of_cuspRapidDecay
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:15:32.651639+00:00
-- url     : https://prove2.me/theorems/68e6d3ff-daec-56ef-9281-3b7855c15292
-- title:
--   Lift Conv: lift Integ of cusp Rapid Decay
-- statement:
--   The Lift Conv construction uses the lift Integ of cusp Rapid Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftIntegOfCuspRapidDecay.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftIntegOfCuspRapidDecay.lean#L11-L12

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminormsStatement
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftIntegOfCuspRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftConv

theorem GlobalTheory.Chain.LiftConv.liftInteg_of_cuspRapidDecay : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, GlobalTheory.Chain.LiftInteg D := by sorry
