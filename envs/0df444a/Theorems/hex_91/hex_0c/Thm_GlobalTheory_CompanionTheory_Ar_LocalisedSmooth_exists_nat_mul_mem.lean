-- Prove2me | Theorems.hex_91.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_LocalisedSmooth_exists_nat_mul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.exists_nat_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:26.655262+00:00
-- url     : https://prove2.me/theorems/910c9d73-4fcb-40ab-8644-76d97f15572e
-- title:
--   Localised Smooth: exists nat mul mem
-- statement:
--   The Localised Smooth construction uses the exists nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L21-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L21-L48

import Mathlib
import Definitions.hex_73.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocalisedSmooth

theorem GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.exists_nat_mul_mem {Ω : Type} [Field Ω] [CharZero Ω] (A : Subalgebra ℤ Ω) {x : Ω}
    (hx : x ∈ Algebra.adjoin ℚ (A : Set Ω)) : ∃ N : ℕ, N ≠ 0 ∧ (N : Ω) * x ∈ A := by sorry
