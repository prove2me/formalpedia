-- Prove2me | Theorems.hex_89.hex_ed.Thm_GlobalTheory_LeviGA_blkGL_block
-- name    : GlobalTheory.LeviGA.blkGL_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:01.862696+00:00
-- url     : https://prove2.me/theorems/89ed895c-91e0-4834-9f88-299dddf22f11
-- title:
--   Levi GA: blk GL block
-- statement:
--   The Levi GA construction uses the blk GL block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L42-L51

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LeviGA
variable {R S : Type} [CommRing R] [CommRing S] {a r : ℕ}

theorem GlobalTheory.LeviGA.blkGL_block (h : r ≤ a) (p : GL (Fin r) R × GL (Fin (a - r)) R) (i j : Fin a) :
    ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ (blkGL h p : Matrix (Fin a) (Fin a) R) i j = 0 := by sorry
