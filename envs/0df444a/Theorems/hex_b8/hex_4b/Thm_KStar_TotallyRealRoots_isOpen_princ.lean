-- Prove2me | Theorems.hex_b8.hex_4b.Thm_KStar_TotallyRealRoots_isOpen_princ
-- name    : KStar.TotallyRealRoots.isOpen_princ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:50:40.418281+00:00
-- url     : https://prove2.me/theorems/b84b6e6f-7e4e-46a2-9ea4-a957f7f659a4
-- title:
--   Totally Real Roots: is Open princ
-- statement:
--   The Totally Real Roots construction uses the is Open princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/PrincTop.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/PrincTop.lean#L27-L38

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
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

theorem KStar.TotallyRealRoots.isOpen_princ (a : ℕ) : IsOpen (princ l a : Set ℤ_[l]ˣ) := by sorry
