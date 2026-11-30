-- Prove2me | Theorems.hex_8b.hex_33.Thm_GlobalTheory_MirTower_conj_mem_lateU
-- name    : GlobalTheory.MirTower.conj_mem_lateU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:20:33.071823+00:00
-- url     : https://prove2.me/theorems/8b33458b-34ec-42e3-a900-6fb8d173e86a
-- title:
--   Mir Tower: conj mem late U
-- statement:
--   The Mir Tower construction uses the conj mem late U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L88-L95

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

theorem GlobalTheory.MirTower.conj_mem_lateU {n : ℕ} {γ u : GL (Fin a) R} (hγ : γ ∈ mirU R a n) (hu : u ∈ lateU R a n) :
    γ⁻¹ * u * γ ∈ lateU R a n := by sorry
