-- Prove2me | Theorems.hex_a9.hex_32.Thm_GlobalTheory_RootOfUnityEqOne_eq_one_of_pow_eq_one
-- name    : GlobalTheory.RootOfUnityEqOne.eq_one_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:40:18.250428+00:00
-- url     : https://prove2.me/theorems/a93293d6-b728-56d6-80d0-03a37b48f62f
-- title:
--   Root Of Unity Eq One: eq one of pow eq one
-- statement:
--   The Root Of Unity Eq One construction uses the eq one of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfPowEqOne.lean#L7-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfPowEqOne.lean#L7-L53

import Mathlib
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootOfUnityEqOne
open IsLocalRing

theorem GlobalTheory.RootOfUnityEqOne.eq_one_of_pow_eq_one {F : Type} [Field F] (V : ValuationSubring F) {m : ℕ}
    (hm : V.valuation (m : F) = 1) {ζ : F} (hζ : ζ ^ m = 1)
    (h1 : V.valuation (ζ - 1) < 1) : ζ = 1 := by sorry
