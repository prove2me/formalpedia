-- Prove2me | Theorems.hex_ba.hex_17.Thm_GlobalTheory_MirTower_mem_mirU_last
-- name    : GlobalTheory.MirTower.mem_mirU_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:45.131488+00:00
-- url     : https://prove2.me/theorems/ba17cdfd-cee4-55ee-9705-9237bf83bb2a
-- title:
--   Mir Tower: mem mir U last
-- statement:
--   The Mir Tower construction uses the mem mir U last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L54-L61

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

theorem GlobalTheory.MirTower.mem_mirU_last {n : ℕ} {g : GL (Fin (n + 1)) R} :
    g ∈ mirU R (n + 1) n ↔ ∀ k, g.val (Fin.last n) k = if k = Fin.last n then 1 else 0 := by sorry
