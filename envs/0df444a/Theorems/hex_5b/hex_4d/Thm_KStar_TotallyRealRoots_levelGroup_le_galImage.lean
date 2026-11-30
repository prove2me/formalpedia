-- Prove2me | Theorems.hex_5b.hex_4d.Thm_KStar_TotallyRealRoots_levelGroup_le_galImage
-- name    : KStar.TotallyRealRoots.levelGroup_le_galImage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:11:15.509816+00:00
-- url     : https://prove2.me/theorems/5b4df9d4-d067-4dd2-be22-1ddbd557d906
-- title:
--   Totally Real Roots: level Group le gal Image
-- statement:
--   The Totally Real Roots construction uses the level Group le gal Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAbelian.lean#L65-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAbelian.lean#L65-L89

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

theorem KStar.TotallyRealRoots.levelGroup_le_galImage (E : IntermediateField ℚ K) :
    levelGroup l N (fieldSubgroup N K E) ≤ galImage l E := by sorry
