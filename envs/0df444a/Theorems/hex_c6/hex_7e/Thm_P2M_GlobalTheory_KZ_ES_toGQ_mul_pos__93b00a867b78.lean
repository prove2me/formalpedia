-- Prove2me | Theorems.hex_c6.hex_7e.Thm_P2M_GlobalTheory_KZ_ES_toGQ_mul_pos__93b00a867b78
-- name    : P2M_GlobalTheory_KZ_ES_toGQ_mul_pos__93b00a867b78
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:41.429484+00:00
-- url     : https://prove2.me/theorems/c67ec4f9-3adc-5066-8983-eb86701c48b7
-- title:
--   P2 M Global Theory KZ ES to GQ mul pos  93b00a867b78: P2 M Global Theory KZ ES to GQ mul pos  93b00a867b78
-- statement:
--   The P2 M Global Theory KZ ES to GQ mul pos  93b00a867b78 construction uses the P2 M Global Theory KZ ES to GQ mul pos  93b00a867b78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTranslateNormProductEqOfDvd.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTranslateNormProductEqOfDvd.lean#L8-L16

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_d0.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES

theorem P2M_GlobalTheory_KZ_ES_toGQ_mul_pos__93b00a867b78 (m m' : Matrix (Fin 2) (Fin 2) ℤ) (h : 0 < m.det) (h' : 0 < m'.det) :
    toGQ (m * m') = toGQ m * toGQ m' := by sorry

alias «GlobalTheory».«KZ».«ES».«toGQ_mul_pos'» := P2M_GlobalTheory_KZ_ES_toGQ_mul_pos__93b00a867b78
