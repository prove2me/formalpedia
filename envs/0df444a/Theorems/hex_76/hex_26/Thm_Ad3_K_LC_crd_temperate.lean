-- Prove2me | Theorems.hex_76.hex_26.Thm_Ad3_K_LC_crd_temperate
-- name    : Ad3.K.LC.crd_temperate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:32.989837+00:00
-- url     : https://prove2.me/theorems/762688ec-03d0-59a4-9b5f-18bdab2e81eb
-- title:
--   LC: crd temperate
-- statement:
--   The LC construction uses the crd temperate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/CrdcTemperate.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/CrdcTemperate.lean#L17-L23

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_ae.hex_a9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_CrdcTemperate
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

theorem Ad3.K.LC.crd_temperate (r : Fin 2) (i : Fin 3) : (crd r i).HasTemperateGrowth := by sorry
