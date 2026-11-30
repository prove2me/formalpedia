-- Prove2me | Theorems.hex_a1.hex_69.Thm_GlobalTheory_TriDiagFrames_mul_entry_mem
-- name    : GlobalTheory.TriDiagFrames.mul_entry_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:11.652276+00:00
-- url     : https://prove2.me/theorems/a1694306-e317-4356-884f-6e22e1a81254
-- title:
--   Tri Diag Frames: mul entry mem
-- statement:
--   The Tri Diag Frames construction uses the mul entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L54-L56

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]

theorem GlobalTheory.TriDiagFrames.mul_entry_mem {N : ℕ} (O : ValuationSubring K) (A B : Matrix (Fin N) (Fin N) K)
    (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O) (i j : Fin N) : (A * B) i j ∈ O := by sorry
