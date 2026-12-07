-- Prove2me | Theorems.hex_68.hex_a9.Thm_Ad3_K_LC_crqc_temperate
-- name    : Ad3.K.LC.crqc_temperate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:15.463523+00:00
-- url     : https://prove2.me/theorems/68a980fd-6aa7-56a3-ab9a-e68037e34ab8
-- title:
--   LC: crqc temperate
-- statement:
--   The LC construction uses the crqc temperate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/TemperedDerivatives/StepsD.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/TemperedDerivatives/StepsD.lean#L14-L19

import Definitions.hex_ae.hex_a9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_CrdcTemperate
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix LineDeriv
open Ad3 Ad3.K Ad3.K.LC

theorem Ad3.K.LC.crqc_temperate (a : Fin 2) : (crqc a).HasTemperateGrowth := by sorry
