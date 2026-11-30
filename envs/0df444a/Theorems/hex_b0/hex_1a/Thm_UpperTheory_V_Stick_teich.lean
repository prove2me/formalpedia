-- Prove2me | Theorems.hex_b0.hex_1a.Thm_UpperTheory_V_Stick_teich
-- name    : UpperTheory.V.Stick.teich
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:59:56.814294+00:00
-- url     : https://prove2.me/theorems/b01aed54-14e4-5f81-84fd-99c0202c9c97
-- title:
--   Stick: teich
-- statement:
--   The Stick construction uses the teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/ImportsTer.lean#L6-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/ImportsTer.lean#L6-L91

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_dc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors

theorem UpperTheory.V.Stick.teich :
    ∀ (R : Type) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] (π : R →+* ZMod p) (M d : ℕ) (ζ : R),
    IsPrimitiveRoot ζ M → IsPrimitiveRoot (π ζ) M → M * d = p - 1 →
    ∃ χ : MulChar (ZMod p) R, (∀ x : ZMod p, x ≠ 0 → χ x ^ M = 1 ∧ π (χ x) = x ^ d) ∧ orderOf χ = M := by sorry
