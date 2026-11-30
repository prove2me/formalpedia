-- Prove2me | Theorems.hex_6a.hex_1b.Thm_GlobalTheory_MirTower_blkU_mem_lateU
-- name    : GlobalTheory.MirTower.blkU_mem_lateU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:34:16.684842+00:00
-- url     : https://prove2.me/theorems/6a1bb7fb-ef9a-5f37-997a-c2c3f889432f
-- title:
--   Mir Tower: blk U mem late U
-- statement:
--   The Mir Tower construction uses the blk U mem late U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L108-L109

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.MirTower.blkU_mem_lateU {m n : ℕ} (h : m ≤ n) (y : UnipotentBlockColumnIndex a n n → R) : blkU y ∈ lateU R a m := by sorry
