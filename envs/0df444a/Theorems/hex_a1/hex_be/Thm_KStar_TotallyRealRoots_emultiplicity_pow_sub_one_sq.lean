-- Prove2me | Theorems.hex_a1.hex_be.Thm_KStar_TotallyRealRoots_emultiplicity_pow_sub_one_sq
-- name    : KStar.TotallyRealRoots.emultiplicity_pow_sub_one_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:33.881799+00:00
-- url     : https://prove2.me/theorems/a1bed287-1aee-593a-93e6-a9746c48e816
-- title:
--   Totally Real Roots: emultiplicity pow sub one sq
-- statement:
--   The Totally Real Roots construction uses the emultiplicity pow sub one sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/EmultiplicityPowSubOneOdd.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/EmultiplicityPowSubOneOdd.lean#L72-L88

import Definitions.hex_56.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LeNuIffPowMemPrinc
import Definitions.hex_1a.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EmultiplicityPowSubOneOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]

theorem KStar.TotallyRealRoots.emultiplicity_pow_sub_one_sq {u : ℤ_[l]} (hu : (l : ℤ_[l]) ^ 2 ∣ u - 1) (n : ℕ) :
    emultiplicity (l : ℤ_[l]) (u ^ n - 1) =
      emultiplicity (l : ℤ_[l]) (u - 1) + emultiplicity l n := by sorry
