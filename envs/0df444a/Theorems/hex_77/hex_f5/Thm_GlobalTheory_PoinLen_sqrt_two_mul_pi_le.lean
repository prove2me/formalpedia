-- Prove2me | Theorems.hex_77.hex_f5.Thm_GlobalTheory_PoinLen_sqrt_two_mul_pi_le
-- name    : GlobalTheory.PoinLen.sqrt_two_mul_pi_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:12:16.951411+00:00
-- url     : https://prove2.me/theorems/77f50d6e-908d-5059-aed5-e93f24d6585b
-- title:
--   Poin Len: sqrt two mul pi le
-- statement:
--   The Poin Len construction uses the sqrt two mul pi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PoincareNormCoordinateVectorMulLengthLeFive.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PoincareNormCoordinateVectorMulLengthLeFive.lean#L24-L27

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_f6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PoincareNormCoordinateVectorMulLengthLeFive
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PoinLen

theorem GlobalTheory.PoinLen.sqrt_two_mul_pi_le : √(2 * Real.pi ^ 2) ≤ 5 := by sorry
