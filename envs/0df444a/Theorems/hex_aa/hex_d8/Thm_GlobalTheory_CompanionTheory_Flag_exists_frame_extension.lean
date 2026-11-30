-- Prove2me | Theorems.hex_aa.hex_d8.Thm_GlobalTheory_CompanionTheory_Flag_exists_frame_extension
-- name    : GlobalTheory.CompanionTheory.Flag.exists_frame_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:25.027382+00:00
-- url     : https://prove2.me/theorems/aad8c451-6c26-52c0-acf2-1ebc0cb82408
-- title:
--   Flag: exists frame extension
-- statement:
--   The Flag construction uses the exists frame extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagOrthonormalAdaptedBasis.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagOrthonormalAdaptedBasis.lean#L8-L35

import Mathlib
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagOrthonormalAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Flag

theorem GlobalTheory.CompanionTheory.Flag.exists_frame_extension {n D : ℕ} (C : Matrix (Fin n) (Fin D) ℂ) (h1 : Cᴴ * C = 1)
    (U : Submodule ℂ (Fin n → ℂ)) (hU : ∀ v, C *ᵥ v ∈ U) :
    ∃ (r : ℕ) (B : Matrix (Fin n) (Fin r) ℂ), Bᴴ * B = 1 ∧ Cᴴ * B = 0 ∧
      ∀ y, y ∈ U ↔ ∃ u w, y = C *ᵥ u + B *ᵥ w := by sorry
