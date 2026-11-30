-- Prove2me | Theorems.hex_50.hex_a5.Thm_KStar_TotallyRealRoots_exists_aut_pow_roots
-- name    : KStar.TotallyRealRoots.exists_aut_pow_roots
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:15.402832+00:00
-- url     : https://prove2.me/theorems/50a508c0-70dc-4166-82cf-e7177550f991
-- title:
--   Totally Real Roots: exists aut pow roots
-- statement:
--   The Totally Real Roots construction uses the exists aut pow roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalAut.lean#L5-L25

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

theorem KStar.TotallyRealRoots.exists_aut_pow_roots (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic ℚ Ω] {M : ℕ} [NeZero M] (a : (ZMod M)ˣ) :
    ∃ g : Ω ≃ₐ[ℚ] Ω, ∀ ζ : Ω, ζ ^ M = 1 → g ζ = ζ ^ (a : ZMod M).val := by sorry
