-- Prove2me | Theorems.hex_52.hex_c9.Thm_GlobalTheory_CompanionTheory_BasicCover_exists_pow_smul_eq_zero
-- name    : GlobalTheory.CompanionTheory.BasicCover.exists_pow_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:08:53.569622+00:00
-- url     : https://prove2.me/theorems/52c9750f-29e9-4c78-8b42-ac66901ac8d2
-- title:
--   Basic Cover: exists pow smul eq zero
-- statement:
--   The Basic Cover construction uses the exists pow smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationSheafGlueModules.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationSheafGlueModules.lean#L17-L24

import Mathlib
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasicCover

theorem GlobalTheory.CompanionTheory.BasicCover.exists_pow_smul_eq_zero {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (t : R) (φ : M →ₗ[R] M')
    [IsLocalizedModule (Submonoid.powers t) φ] (y : M) (h : φ y = 0) :
    ∃ n : ℕ, t ^ n • y = 0 := by sorry
