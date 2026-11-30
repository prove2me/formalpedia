-- Prove2me | Theorems.hex_99.hex_14.Thm_GlobalTheory_RadCov_exists_orthonormal_block_frame
-- name    : GlobalTheory.RadCov.exists_orthonormal_block_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:34.726246+00:00
-- url     : https://prove2.me/theorems/99147a23-892b-5c27-8464-931d1810c3a0
-- title:
--   Rad Cov: exists orthonormal block frame
-- statement:
--   The Rad Cov construction uses the exists orthonormal block frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBlockFrameOfComplexFlag.lean#L40-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBlockFrameOfComplexFlag.lean#L40-L113

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_bb.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBlockFrameOfComplexFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.RadCov
open scoped InnerProductSpace

theorem GlobalTheory.RadCov.exists_orthonormal_block_frame :
    ∀ (n m : ℕ) (W : ℕ → Submodule ℂ (Fin n → ℂ)) (r : ℕ → ℕ), Monotone W → W 0 = ⊥ →
      (∀ b, m ≤ b → W b = ⊤) →
      (∀ b, Module.finrank ℂ (W (b + 1)) = Module.finrank ℂ (W b) + r b) →
      ∃ U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ, Biorth r m U (fun b => (U b)ᴴ) ∧
        ∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0 := by sorry
