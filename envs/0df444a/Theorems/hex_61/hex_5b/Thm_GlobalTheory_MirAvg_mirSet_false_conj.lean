-- Prove2me | Theorems.hex_61.hex_5b.Thm_GlobalTheory_MirAvg_mirSet_false_conj
-- name    : GlobalTheory.MirAvg.mirSet_false_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:33:24.452516+00:00
-- url     : https://prove2.me/theorems/615bf732-ad86-5c9f-9e2d-bca0df468df9
-- title:
--   Mir Avg: mir Set false conj
-- statement:
--   The Mir Avg construction uses the mir Set false conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L52-L71

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetCharacterAverageVectorIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg
open Matrix
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.MirAvg.mirSet_false_conj {r : ℕ} (a : Fin r → ZMod g) (y z : Gn g r) :
    mirSet a false (y * z * y⁻¹) ↔ mirSet (a ᵥ* (y : Mt g r)) false z := by sorry
