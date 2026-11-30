-- Prove2me | Theorems.hex_53.hex_a7.Thm_KStar_TotallyRealRoots_cyclotomicCharacter_conj
-- name    : KStar.TotallyRealRoots.cyclotomicCharacter_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:04.299453+00:00
-- url     : https://prove2.me/theorems/53a7aa8d-ba29-58f3-adac-6b24b3090c60
-- title:
--   Totally Real Roots: cyclotomic Character conj
-- statement:
--   The Totally Real Roots construction uses the cyclotomic Character conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/FinrankAdjoinRootsEqRootDeg.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/FinrankAdjoinRootsEqRootDeg.lean#L46-L49

import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
import Definitions.hex_fc.hex_1c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuBasic
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_TotientLeOfCycPowEqOne
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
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

theorem KStar.TotallyRealRoots.cyclotomicCharacter_conj {Ω Ω' : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field Ω']
    [CharZero Ω'] [IsAlgClosed Ω'] (e : Ω ≃+* Ω') (g : Ω ≃+* Ω) (g' : Ω' ≃+* Ω')
    (h : ∀ x, g' (e x) = e (g x)) :
    cyclotomicCharacter Ω' l g' = cyclotomicCharacter Ω l g := by sorry
