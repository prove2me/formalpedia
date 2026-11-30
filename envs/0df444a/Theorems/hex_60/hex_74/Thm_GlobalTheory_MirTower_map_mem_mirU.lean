-- Prove2me | Theorems.hex_60.hex_74.Thm_GlobalTheory_MirTower_map_mem_mirU
-- name    : GlobalTheory.MirTower.map_mem_mirU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:00.269834+00:00
-- url     : https://prove2.me/theorems/6074472b-f74d-5cb4-b803-cb9d77beae92
-- title:
--   Mir Tower: map mem mir U
-- statement:
--   The Mir Tower construction uses the map mem mir U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L177-L181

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

theorem GlobalTheory.MirTower.map_mem_mirU {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ} {g : GL (Fin a) R} (hg : g ∈ mirU R a m) :
    GeneralLinearGroup.map φ g ∈ mirU S a m := by sorry
