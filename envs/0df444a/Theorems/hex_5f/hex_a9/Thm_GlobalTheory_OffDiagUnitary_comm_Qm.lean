-- Prove2me | Theorems.hex_5f.hex_a9.Thm_GlobalTheory_OffDiagUnitary_comm_Qm
-- name    : GlobalTheory.OffDiagUnitary.comm_Qm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:51.973509+00:00
-- url     : https://prove2.me/theorems/5fa90635-e064-42d4-aa47-5826358ddb73
-- title:
--   Off Diag Unitary: comm Qm
-- statement:
--   The Off Diag Unitary construction uses the comm Qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L30-L32

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalBlockSumSqNormBlockUnitaryInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagUnitary

theorem GlobalTheory.OffDiagUnitary.comm_Qm {n : ℕ} {ε : Fin n → Bool} {a : Matrix (Fin n) (Fin n) ℂ}
    (h : a * Jm ε = Jm ε * a) : a * Qm ε = Qm ε * a := by sorry
