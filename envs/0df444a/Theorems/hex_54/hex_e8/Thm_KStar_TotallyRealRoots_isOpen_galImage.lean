-- Prove2me | Theorems.hex_54.hex_e8.Thm_KStar_TotallyRealRoots_isOpen_galImage
-- name    : KStar.TotallyRealRoots.isOpen_galImage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:16.537053+00:00
-- url     : https://prove2.me/theorems/54e8a8fe-5aa6-5c6e-aac8-97a02e009d4f
-- title:
--   Totally Real Roots: is Open gal Image
-- statement:
--   The Totally Real Roots construction uses the is Open gal Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalOpen.lean#L90-L103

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

theorem KStar.TotallyRealRoots.isOpen_galImage [NumberField E] : IsOpen (galImage l E : Set ℤ_[l]ˣ) := by sorry
