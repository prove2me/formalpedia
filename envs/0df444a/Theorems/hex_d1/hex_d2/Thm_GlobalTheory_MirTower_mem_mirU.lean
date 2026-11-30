-- Prove2me | Theorems.hex_d1.hex_d2.Thm_GlobalTheory_MirTower_mem_mirU
-- name    : GlobalTheory.MirTower.mem_mirU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:02.50977+00:00
-- url     : https://prove2.me/theorems/d1d2df9b-68fe-5c22-a838-84ac79f7d6a4
-- title:
--   Mir Tower: mem mir U
-- statement:
--   The Mir Tower construction uses the mem mir U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L40-L41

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

theorem GlobalTheory.MirTower.mem_mirU {m : ℕ} {g : GL (Fin a) R} :
    g ∈ mirU R a m ↔ ∀ i k : Fin a, m ≤ (i : ℕ) → k ≤ i → g.val i k = (1 : Matrix (Fin a) (Fin a) R) i k := by sorry
