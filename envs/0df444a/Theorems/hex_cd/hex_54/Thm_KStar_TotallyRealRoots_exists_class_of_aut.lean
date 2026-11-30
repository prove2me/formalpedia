-- Prove2me | Theorems.hex_cd.hex_54.Thm_KStar_TotallyRealRoots_exists_class_of_aut
-- name    : KStar.TotallyRealRoots.exists_class_of_aut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:07.346598+00:00
-- url     : https://prove2.me/theorems/cd5405fa-15ba-4e37-8b68-a8ecedf518de
-- title:
--   Totally Real Roots: exists class of aut
-- statement:
--   The Totally Real Roots construction uses the exists class of aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L45-L50

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots

theorem KStar.TotallyRealRoots.exists_class_of_aut {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {N : ℕ} [NeZero N]
    (g : Ω ≃+* Ω) : ∃ a : (ZMod N)ˣ, ∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ ^ (a : ZMod N).val := by sorry
