-- Prove2me | Theorems.hex_50.hex_ed.Thm_KStar_TotallyRealRoots_resOrder_galImage
-- name    : KStar.TotallyRealRoots.resOrder_galImage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:52:52.084933+00:00
-- url     : https://prove2.me/theorems/50ed85d5-df12-5ca7-bc70-0edf66a32040
-- title:
--   Totally Real Roots: res Order gal Image
-- statement:
--   The Totally Real Roots construction uses the res Order gal Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalDegree.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalDegree.lean#L37-L42

import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_8a.hex_bd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDegree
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

theorem KStar.TotallyRealRoots.resOrder_galImage [CharZero E] :
    resOrder l (galImage l E) = Module.finrank E (adjoinRoots E l) := by sorry
