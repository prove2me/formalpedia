-- Prove2me | Theorems.hex_bd.hex_1e.Thm_KStar_TotallyRealRoots_galImage_le_levelGroup
-- name    : KStar.TotallyRealRoots.galImage_le_levelGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:11:34.309255+00:00
-- url     : https://prove2.me/theorems/bd1e2ff7-c5db-4541-94f0-d9a0e30fae29
-- title:
--   Totally Real Roots: gal Image le level Group
-- statement:
--   The Totally Real Roots construction uses the gal Image le level Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAbelian.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAbelian.lean#L47-L63

import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_41.hex_d8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelLift
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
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
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem KStar.TotallyRealRoots.galImage_le_levelGroup (E : IntermediateField ℚ K) :
    galImage l E ≤ levelGroup l N (fieldSubgroup N K E) := by sorry
