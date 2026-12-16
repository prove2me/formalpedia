-- Prove2me | Theorems.hex_ba.hex_e0.Thm_GlobalTheory_T_seriesUpdate_preserves_parameterFreeConditions_rayFields
-- name    : GlobalTheory.T.seriesUpdate_preserves_parameterFreeConditions_rayFields
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:51.557815+00:00
-- url     : https://prove2.me/theorems/bae0bebb-6869-5343-a31b-5fa05df63e70
-- title:
--   T: series Update preserves parameter Free Conditions ray Fields
-- statement:
--   The T construction uses the series Update preserves parameter Free Conditions ray Fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SeriesUpdatePreservesParametersFreeConditionsRayFielStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SeriesUpdatePreservesParametersFreeConditionsRayFielStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParamFreeConditionsRayField
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_f3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParametersFreeConditionsRayFielStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seriesUpdate_preserves_parameterFreeConditions_rayFields : ∀ (D : D7) (nch : NChoice D) (s : Side D nch) (EX : ErrX D) (xd : ThData D) kap lam err, (s.Ties EX xd → (s.upd kap lam err).Ties EX xd) ∧ (s.Rays → (s.upd kap lam err).Rays) := by sorry
