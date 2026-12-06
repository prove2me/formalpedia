-- Prove2me | Theorems.hex_c7.hex_ed.Thm_GlobalTheory_WeilIntegral_exists_prime_dvd_of_etale
-- name    : GlobalTheory.WeilIntegral.exists_prime_dvd_of_etale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:54.390488+00:00
-- url     : https://prove2.me/theorems/c7ed81fd-0a7d-5504-9b04-224a8f9a1789
-- title:
--   Weil Integral: exists prime dvd of etale
-- statement:
--   The Weil Integral construction uses the exists prime dvd of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreNotInClosureOfValuationRing.lean#L74-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreNotInClosureOfValuationRing.lean#L74-L106

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_e0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosureOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilIntegral

theorem GlobalTheory.WeilIntegral.exists_prime_dvd_of_etale {O B : Type} [CommRing O] [IsDomain O] [ValuationRing O] [CommRing B]
    [IsDomain B] [Algebra O B] {n : ℕ} (φ : MvPolynomial (Fin n) O →ₐ[O] B) (hφ : φ.Etale) (f : B) (hf : f ≠ 0)
    (q : Ideal B) [q.IsPrime] :
    ∃ (q' : Ideal B) (g : B) (c : O), q'.IsPrime ∧ (∀ x : O, algebraMap O B x ∈ q → algebraMap O B x ∈ q') ∧
      g ∉ q' ∧ c ≠ 0 ∧ f ∣ algebraMap O B c * g := by sorry
