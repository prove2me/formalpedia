-- Prove2me | Theorems.hex_4b.hex_83.Thm_GlobalTheory_MirTower_mem_mirU_zero
-- name    : GlobalTheory.MirTower.mem_mirU_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:57.161941+00:00
-- url     : https://prove2.me/theorems/4b835a72-f602-5cad-990c-6f373ccca490
-- title:
--   Mir Tower: mem mir U zero
-- statement:
--   The Mir Tower construction uses the mem mir U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L45-L52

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

theorem GlobalTheory.MirTower.mem_mirU_zero {g : GL (Fin a) R} :
    g ∈ mirU R a 0 ↔ (∀ i k : Fin a, k < i → g.val i k = 0) ∧ ∀ i, g.val i i = 1 := by sorry
