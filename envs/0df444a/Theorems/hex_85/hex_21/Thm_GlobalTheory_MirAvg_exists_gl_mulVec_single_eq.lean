-- Prove2me | Theorems.hex_85.hex_21.Thm_GlobalTheory_MirAvg_exists_gl_mulVec_single_eq
-- name    : GlobalTheory.MirAvg.exists_gl_mulVec_single_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:15:37.309991+00:00
-- url     : https://prove2.me/theorems/85213f67-79fb-4806-b9d7-eeef84f8e709
-- title:
--   Mir Avg: exists gl mul Vec single eq
-- statement:
--   The Mir Avg construction uses the exists gl mul Vec single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean#L13-L30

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

theorem GlobalTheory.MirAvg.exists_gl_mulVec_single_eq {r : ℕ} (i : Fin r) {a : Fin r → ZMod g} (ha : a ≠ 0) :
    ∃ y : Gn g r, (y : Mt g r) *ᵥ Pi.single i 1 = a := by sorry
