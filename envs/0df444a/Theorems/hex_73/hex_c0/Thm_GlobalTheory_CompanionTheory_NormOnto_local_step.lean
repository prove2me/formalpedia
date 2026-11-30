-- Prove2me | Theorems.hex_73.hex_c0.Thm_GlobalTheory_CompanionTheory_NormOnto_local_step
-- name    : GlobalTheory.CompanionTheory.NormOnto.local_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:34.007733+00:00
-- url     : https://prove2.me/theorems/73c0ab70-2058-5216-8c24-0a9571b39792
-- title:
--   Norm Onto: local step
-- statement:
--   The Norm Onto construction uses the local step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L107-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L107-L203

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
variable {B : Type*} [CommRing B]

theorem GlobalTheory.CompanionTheory.NormOnto.local_step [Finite B] (T : RingAut B) (ℓ : ℕ) (hℓ : 0 < ℓ) (hT : T ^ ℓ = 1)
    (n : ℕ) (x y : Fin n → B)
    (hxy : ∀ j < ℓ, ∑ i, x i * (T ^ j) (y i) = if j = 0 then 1 else 0)
    (a : B) (ha : IsUnit a) (hfix : T a = a) (m : Ideal B) (hm : m.IsMaximal) :
    ∃ w : B, w ∉ m ∧ ∀ c : B, c - w ∈ m →
      (∀ i, ¬ Function.minimalPeriod (pull T) m ∣ i → c - 1 ∈ (pull T)^[i] m) →
      ∏ i ∈ range ℓ, (T ^ i) c - a ∈ m := by sorry
