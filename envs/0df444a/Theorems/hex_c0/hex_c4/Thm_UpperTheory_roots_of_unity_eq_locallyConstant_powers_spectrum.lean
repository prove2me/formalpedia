-- Prove2me | Theorems.hex_c0.hex_c4.Thm_UpperTheory_roots_of_unity_eq_locallyConstant_powers_spectrum
-- name    : UpperTheory.roots_of_unity_eq_locallyConstant_powers_spectrum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:19.704596+00:00
-- url     : https://prove2.me/theorems/c0c46473-4a42-5f8a-aa78-4f455b92037f
-- title:
--   Upper Theory: roots of unity eq locally Constant powers spectrum
-- statement:
--   The Upper Theory construction uses the roots of unity eq locally Constant powers spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RootsOfUnityEqLocallyConstantPowersSpectrum.lean#L16-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RootsOfUnityEqLocallyConstantPowersSpectrum.lean#L16-L100

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_dc.hex_cb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RootsOfUnityEqLocallyConstantPowersSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et

theorem UpperTheory.roots_of_unity_eq_locallyConstant_powers_spectrum :
    ∀ (S : Type) [CommRing S] (q : ℕ) [NeZero q] (ζ : S), GoodRoot q ζ →
      (∀ g : LocallyConstant (PrimeSpectrum S) (ZMod q), ∃ w : S, w ^ q = 1 ∧ ∀ p : PrimeSpectrum S, w - ζ ^ (g p).val ∈ p.asIdeal) ∧
      (∀ w : S, w ^ q = 1 → ∃ g : LocallyConstant (PrimeSpectrum S) (ZMod q), ∀ p : PrimeSpectrum S, w - ζ ^ (g p).val ∈ p.asIdeal) ∧
      ∀ (a b : ZMod q) (p : PrimeSpectrum S), ζ ^ a.val - ζ ^ b.val ∈ p.asIdeal → a = b := by sorry
