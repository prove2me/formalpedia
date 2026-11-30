-- Prove2me | Theorems.hex_c1.hex_13.Thm_KStar_TotallyRealRoots_finiteIndex_of_index_map_le
-- name    : KStar.TotallyRealRoots.finiteIndex_of_index_map_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:11:33.731799+00:00
-- url     : https://prove2.me/theorems/c113e2e4-1cbb-4a97-a7e0-5703fbb97b82
-- title:
--   Totally Real Roots: finite Index of index map le
-- statement:
--   The Totally Real Roots construction uses the finite Index of index map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L34-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L34-L88

import Definitions.hex_8a.hex_bd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDegree
import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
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
variable {E : Type*} [Field E]

theorem KStar.TotallyRealRoots.finiteIndex_of_index_map_le {U : Subgroup ℤ_[l]ˣ} (hU : IsClosed (U : Set ℤ_[l]ˣ)) {B : ℕ}
    (h : ∀ n, (U.map (redPow l n)).index ≤ B) : U.FiniteIndex := by sorry
