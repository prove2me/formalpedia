-- Prove2me | Theorems.hex_6c.hex_8b.Thm_KStar_Schema_span_eq_top_of_irreducible
-- name    : KStar.Schema.span_eq_top_of_irreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:01:07.971658+00:00
-- url     : https://prove2.me/theorems/6c8b9cb4-aebf-50e0-9452-67f5f0e6e5be
-- title:
--   Schema: span eq top of irreducible
-- statement:
--   The Schema construction uses the span eq top of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/Burnside.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/Burnside.lean#L16-L35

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

theorem KStar.Schema.span_eq_top_of_irreducible {K : Type*} [Field K] [IsAlgClosed K] (ρ : G →* Matrix n n K)
    (hirr : ∀ N : Submodule K (n → K), (∀ g, ∀ v ∈ N, ρ g *ᵥ v ∈ N) → N = ⊥ ∨ N = ⊤) :
    Submodule.span K (Set.range ρ) = ⊤ := by sorry
