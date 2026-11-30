-- Prove2me | Theorems.hex_49.hex_89.Thm_GlobalTheory_CompanionTheory_BasicCover_pow_smul_eq_zero_mono
-- name    : GlobalTheory.CompanionTheory.BasicCover.pow_smul_eq_zero_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:07:13.448844+00:00
-- url     : https://prove2.me/theorems/4989aca7-9a14-491f-b452-09cd68170d5a
-- title:
--   Basic Cover: pow smul eq zero mono
-- statement:
--   The Basic Cover construction uses the pow smul eq zero mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationSheafGlueModules.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationSheafGlueModules.lean#L12-L15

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

theorem GlobalTheory.CompanionTheory.BasicCover.pow_smul_eq_zero_mono {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (y : M) {n m : ℕ} (hnm : n ≤ m) (h : t ^ n • y = 0) : t ^ m • y = 0 := by sorry
