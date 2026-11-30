-- Prove2me | Theorems.hex_b5.hex_72.Thm_UpperTheory_V_Stick_jacDvd
-- name    : UpperTheory.V.Stick.jacDvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:52:10.167572+00:00
-- url     : https://prove2.me/theorems/b572a1c3-a16d-598d-99f6-35e4f31aad6e
-- title:
--   Stick: jac Dvd
-- statement:
--   The Stick construction uses the jac Dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/JacDvd.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/JacDvd.lean#L6-L25

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_53.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_JacDvd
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

theorem UpperTheory.V.Stick.jacDvd :
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (p : ℕ) [Fact p.Prime] (χ φ : MulChar (ZMod p) R),
    χ ≠ 1 → φ ≠ 1 → χ * φ ≠ 1 → jacobiSum χ φ ∣ (p : R) := by sorry
