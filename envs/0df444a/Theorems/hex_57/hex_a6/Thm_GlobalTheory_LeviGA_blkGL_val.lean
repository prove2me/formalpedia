-- Prove2me | Theorems.hex_57.hex_a6.Thm_GlobalTheory_LeviGA_blkGL_val
-- name    : GlobalTheory.LeviGA.blkGL_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:01.338822+00:00
-- url     : https://prove2.me/theorems/57a63ea9-c0da-56a9-a761-52805558e7ee
-- title:
--   Levi GA: blk GL val
-- statement:
--   The Levi GA construction uses the blk GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L32-L35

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

theorem GlobalTheory.LeviGA.blkGL_val (h : r ≤ a) (p : GL (Fin r) R × GL (Fin (a - r)) R) :
    (blkGL h p : Matrix (Fin a) (Fin a) R) =
      Matrix.reindex (blkEquiv h) (blkEquiv h) (Matrix.fromBlocks (p.1 : Matrix _ _ R) 0 0 (p.2 : Matrix _ _ R)) := by sorry
