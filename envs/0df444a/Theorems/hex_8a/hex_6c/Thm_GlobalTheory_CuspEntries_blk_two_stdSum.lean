-- Prove2me | Theorems.hex_8a.hex_6c.Thm_GlobalTheory_CuspEntries_blk_two_stdSum
-- name    : GlobalTheory.CuspEntries.blk_two_stdSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:30:10.060624+00:00
-- url     : https://prove2.me/theorems/8a6c9c03-04bc-4795-981e-a7be6e4563ee
-- title:
--   Cusp Entries: blk two std Sum
-- statement:
--   The Cusp Entries construction uses the blk two std Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubsingletonJacquetIff.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubsingletonJacquetIff.lean#L8-L15

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_91.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubsingletonJacquetIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CuspEntries

theorem GlobalTheory.CuspEntries.blk_two_stdSum {r t N : ℕ} (h : r + t = N) (a : Fin N) :
    blk (two (stdSum h)) a = decide (r ≤ (a : ℕ)) := by sorry
