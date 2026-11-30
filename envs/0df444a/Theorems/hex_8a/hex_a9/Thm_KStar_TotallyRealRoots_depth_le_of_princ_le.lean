-- Prove2me | Theorems.hex_8a.hex_a9.Thm_KStar_TotallyRealRoots_depth_le_of_princ_le
-- name    : KStar.TotallyRealRoots.depth_le_of_princ_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:27.017472+00:00
-- url     : https://prove2.me/theorems/8aa9a166-3982-537c-8d8f-c21d2c0997aa
-- title:
--   Totally Real Roots: depth le of princ le
-- statement:
--   The Totally Real Roots construction uses the depth le of princ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/NuFinite.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/NuFinite.lean#L33-L39

import Definitions.hex_45.hex_1b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFormula
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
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

theorem KStar.TotallyRealRoots.depth_le_of_princ_le {U : Subgroup ℤ_[l]ˣ} {s : ℕ} (h : princ l s ≤ U) :
    depth l U ≤ ((max 1 s : ℕ) : ℕ∞) := by sorry
