-- Prove2me | Theorems.hex_89.hex_62.Thm_UpperTheory_Reformulated_B_IrreducibleOfSpanningMatrices_irreducible_of_span_eq_top
-- name    : UpperTheory.Reformulated.B.IrreducibleOfSpanningMatrices.irreducible_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:31.248836+00:00
-- url     : https://prove2.me/theorems/8962d7c8-2982-412c-b7ef-34bcfc1855fb
-- title:
--   Irreducible Of Spanning Matrices: irreducible of span eq top
-- statement:
--   The Irreducible Of Spanning Matrices construction uses the irreducible of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleOfSpanningMatrices.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleOfSpanningMatrices.lean#L3-L31

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleOfSpanningMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IrreducibleOfSpanningMatrices.irreducible_of_span_eq_top :
    ∀ {K G ι : Type} [inst : Field K] [inst_1 : Fintype ι]
    [DecidableEq ι] (f : G → Matrix ι ι K),
    Submodule.span K (Set.range f) = ⊤ →
      ∀ (N : Submodule K (ι → K)), (∀ (g : G), ∀ v ∈ N, (f g).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤ := by sorry
