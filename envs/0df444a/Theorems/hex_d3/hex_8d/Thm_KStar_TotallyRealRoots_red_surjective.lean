-- Prove2me | Theorems.hex_d3.hex_8d.Thm_KStar_TotallyRealRoots_red_surjective
-- name    : KStar.TotallyRealRoots.red_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:52:31.993983+00:00
-- url     : https://prove2.me/theorems/d38d07e2-3e03-423a-a698-567da0288e49
-- title:
--   Totally Real Roots: red surjective
-- statement:
--   The Totally Real Roots construction uses the red surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L35-L36

import Definitions.hex_56.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LeNuIffPowMemPrinc
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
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

theorem KStar.TotallyRealRoots.red_surjective : Function.Surjective (red l) := by sorry
