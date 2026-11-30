-- Prove2me | Theorems.hex_a2.hex_25.Thm_GlobalTheory_EmbSepUnram_norm_le_of_mem_sq
-- name    : GlobalTheory.EmbSepUnram.norm_le_of_mem_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:02:15.065131+00:00
-- url     : https://prove2.me/theorems/a2253f15-81e6-5771-907f-b65dc7eb4264
-- title:
--   Emb Sep Unram: norm le of mem sq
-- statement:
--   The Emb Sep Unram construction uses the norm le of mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOfMemSq.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOfMemSq.lean#L35-L45

import Mathlib
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfMemSq
import Theorems.hex_fa.hex_24.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_mem_primeOf
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_natCast_mem_primeOf
import Theorems.hex_d2.hex_f8.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.EmbSepUnram
open GlobalTheory.Proof.IdempotentLatticeSequence (primeOf mem_primeOf primeOf_isMaximal natCast_mem_primeOf norm_int_le)
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EmbSepUnram.norm_le_of_mem_sq {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y : 𝓞 E, ‖φ (y : E)‖ < 1 → ‖φ (y : E)‖ ≤ r) {z : 𝓞 E} (hz : z ∈ primeOf φ ^ 2) :
    ‖φ (z : E)‖ ≤ r * r := by sorry
