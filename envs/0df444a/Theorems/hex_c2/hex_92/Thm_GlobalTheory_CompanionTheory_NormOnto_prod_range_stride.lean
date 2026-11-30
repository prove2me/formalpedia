-- Prove2me | Theorems.hex_c2.hex_92.Thm_GlobalTheory_CompanionTheory_NormOnto_prod_range_stride
-- name    : GlobalTheory.CompanionTheory.NormOnto.prod_range_stride
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:46.99183+00:00
-- url     : https://prove2.me/theorems/c2928a7b-25d7-592f-8c24-893de9111b15
-- title:
--   Norm Onto: prod range stride
-- statement:
--   The Norm Onto construction uses the prod range stride property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L44-L61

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

theorem GlobalTheory.CompanionTheory.NormOnto.prod_range_stride {M : Type*} [CommMonoid M] (f : ℕ → M) (d e : ℕ) (hd : 0 < d)
    (h : ∀ i, ¬ d ∣ i → f i = 1) :
    ∏ i ∈ range (d * e), f i = ∏ j ∈ range e, f (d * j) := by sorry
