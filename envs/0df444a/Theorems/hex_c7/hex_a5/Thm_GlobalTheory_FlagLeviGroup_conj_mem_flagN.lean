-- Prove2me | Theorems.hex_c7.hex_a5.Thm_GlobalTheory_FlagLeviGroup_conj_mem_flagN
-- name    : GlobalTheory.FlagLeviGroup.conj_mem_flagN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:55.599592+00:00
-- url     : https://prove2.me/theorems/c7a5f095-4370-574d-88a6-893d7c04b952
-- title:
--   Flag Levi Group: conj mem flag N
-- statement:
--   The Flag Levi Group construction uses the conj mem flag N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagLeviMaxCompactClosedSubgroups.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagLeviMaxCompactClosedSubgroups.lean#L114-L123

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.FlagLeviGroup.conj_mem_flagN {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) {m u : Formalism.REAL.UJ ε}
    (hm : m ∈ flagM ε W) (hu : u ∈ flagN ε W) : m * u * m⁻¹ ∈ flagN ε W := by sorry
