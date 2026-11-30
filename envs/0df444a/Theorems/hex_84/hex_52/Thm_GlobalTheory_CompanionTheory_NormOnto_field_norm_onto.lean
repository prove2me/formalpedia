-- Prove2me | Theorems.hex_84.hex_52.Thm_GlobalTheory_CompanionTheory_NormOnto_field_norm_onto
-- name    : GlobalTheory.CompanionTheory.NormOnto.field_norm_onto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:45.995687+00:00
-- url     : https://prove2.me/theorems/84529616-2801-47b9-8c65-8a81d5b1d5c4
-- title:
--   Norm Onto: field norm onto
-- statement:
--   The Norm Onto construction uses the field norm onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L9-L42

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto

theorem GlobalTheory.CompanionTheory.NormOnto.field_norm_onto {L : Type*} [Field L] [Finite L] (ρ : RingAut L) (e : ℕ) (he : 0 < e)
    (h1 : ρ ^ e = 1) (hne : ∀ j, 0 < j → j < e → ρ ^ j ≠ 1) (a : L) (ha0 : a ≠ 0) (hfix : ρ a = a) :
    ∃ w : L, w ≠ 0 ∧ ∏ j ∈ range e, (ρ ^ j) w = a := by sorry
