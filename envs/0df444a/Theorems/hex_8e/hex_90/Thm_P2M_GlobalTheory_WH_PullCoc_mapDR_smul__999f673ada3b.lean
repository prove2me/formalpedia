-- Prove2me | Theorems.hex_8e.hex_90.Thm_P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b
-- name    : P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:50:52.384479+00:00
-- url     : https://prove2.me/theorems/8e90a075-75b0-53eb-bba1-36ed2bd6f0e3
-- title:
--   P2 M Global Theory WH Pull Coc map DR smul  999f673ada3b: P2 M Global Theory WH Pull Coc map DR smul  999f673ada3b
-- statement:
--   The P2 M Global Theory WH Pull Coc map DR smul  999f673ada3b construction uses the P2 M Global Theory WH Pull Coc map DR smul  999f673ada3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L79-L81

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K']

theorem P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b {L : Type} [Field L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] (b : K) (w : DR ℂ K) :
    mapDR ℂ K L (b • w) = algebraMap K L b • mapDR ℂ K L w := by sorry

alias «GlobalTheory».«WH».«PullCoc».«mapDR_smul'» := P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b
