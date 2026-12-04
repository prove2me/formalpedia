-- Prove2me | Theorems.hex_8a.hex_15.Thm_GlobalTheory_CasimirCoord_sum_lt_sub
-- name    : GlobalTheory.CasimirCoord.sum_lt_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:24.73996+00:00
-- url     : https://prove2.me/theorems/8a15e7ff-f206-5501-b5aa-09467a6faa44
-- title:
--   Casimir Coord: sum lt sub
-- statement:
--   The Casimir Coord construction uses the sum lt sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCasimirEqRealCasimir.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCasimirEqRealCasimir.lean#L6-L18

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ca.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCasimirEqRealCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.CasimirCoord

theorem GlobalTheory.CasimirCoord.sum_lt_sub : ∀ (n : ℕ) (f : Fin n → ℚ),
    ∑ i, ∑ j, (if i < j then f i - f j else 0) = ∑ i : Fin n, f i * ((n:ℚ) - 1 - 2 * ((i:ℕ):ℚ))
  := by sorry
