-- Prove2me | Theorems.hex_8c.hex_cc.Thm_KStar_TotallyRealRoots_princ_anti
-- name    : KStar.TotallyRealRoots.princ_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:43.380125+00:00
-- url     : https://prove2.me/theorems/8ccccdc0-b446-4461-956c-ef083054a719
-- title:
--   Totally Real Roots: princ anti
-- statement:
--   The Totally Real Roots construction uses the princ anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L18-L21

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

theorem KStar.TotallyRealRoots.princ_anti {a b : ℕ} (h : a ≤ b) : princ l b ≤ princ l a := by sorry
