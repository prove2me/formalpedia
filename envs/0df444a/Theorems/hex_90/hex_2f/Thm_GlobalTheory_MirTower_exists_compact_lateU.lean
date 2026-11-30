-- Prove2me | Theorems.hex_90.hex_2f.Thm_GlobalTheory_MirTower_exists_compact_lateU
-- name    : GlobalTheory.MirTower.exists_compact_lateU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:58.039388+00:00
-- url     : https://prove2.me/theorems/902f0db0-7e8e-5107-8d64-4ff892824a2d
-- title:
--   Mir Tower: exists compact late U
-- statement:
--   The Mir Tower construction uses the exists compact late U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L235-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L235-L266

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
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.MirTower.exists_compact_lateU (n : ℕ) : ∃ K : Set (GA E a), IsCompact K ∧
    ∀ u ∈ lateU (Ad E) a n, ∃ γ ∈ mirU E a 0, ratGL E a γ ∈ lateU (Ad E) a n ∧ ratGL E a γ * u ∈ K := by sorry
