-- Prove2me | Theorems.hex_87.hex_46.Thm_KStar_Schema_span_eq_top_of_residue
-- name    : KStar.Schema.span_eq_top_of_residue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:01:07.84878+00:00
-- url     : https://prove2.me/theorems/874690af-8284-5f2e-b1db-5add0d70f48f
-- title:
--   Schema: span eq top of residue
-- statement:
--   The Schema construction uses the span eq top of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/Burnside.lean#L47-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/Burnside.lean#L47-L80

import Mathlib
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BurnsideEnd
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Schema
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]

theorem KStar.Schema.span_eq_top_of_residue {A K : Type*} [CommRing A] [IsLocalRing A] [Field K]
    (π : A →+* K) (hπ : RingHom.ker π = IsLocalRing.maximalIdeal A) (s : Set (Matrix n n A))
    (hs : Submodule.span K ((fun m : Matrix n n A => m.map π) '' s) = ⊤) :
    Submodule.span A s = ⊤ := by sorry
