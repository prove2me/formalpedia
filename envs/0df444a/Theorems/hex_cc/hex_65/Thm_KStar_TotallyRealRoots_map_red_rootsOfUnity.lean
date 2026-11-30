-- Prove2me | Theorems.hex_cc.hex_65.Thm_KStar_TotallyRealRoots_map_red_rootsOfUnity
-- name    : KStar.TotallyRealRoots.map_red_rootsOfUnity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:40.872132+00:00
-- url     : https://prove2.me/theorems/cc652dd7-6ade-5eb1-af13-20c75bae1bd8
-- title:
--   Totally Real Roots: map red roots Of Unity
-- statement:
--   The Totally Real Roots construction uses the map red roots Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/EqOneOfMemPrincOne.lean#L67-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/EqOneOfMemPrincOne.lean#L67-L85

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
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

theorem KStar.TotallyRealRoots.map_red_rootsOfUnity {o : ℕ} (ho : o ∣ l - 1) :
    (rootsOfUnity o ℤ_[l]).map (red l) = rootsOfUnity o (ZMod l) := by sorry
