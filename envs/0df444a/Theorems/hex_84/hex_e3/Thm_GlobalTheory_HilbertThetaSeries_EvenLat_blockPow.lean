-- Prove2me | Theorems.hex_84.hex_e3.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_blockPow
-- name    : GlobalTheory.HilbertThetaSeries.EvenLat.blockPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:09:45.924366+00:00
-- url     : https://prove2.me/theorems/84e3c146-9cc6-5f1f-920c-638e34d9b32f
-- title:
--   Even Lat: block Pow
-- statement:
--   The Even Lat construction uses the block Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L103-L107

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat

theorem GlobalTheory.HilbertThetaSeries.EvenLat.blockPow {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    (Matrix.fromBlocks T 0 0 S) ^ i = Matrix.fromBlocks (T ^ i) 0 0 (S ^ i) := by sorry
