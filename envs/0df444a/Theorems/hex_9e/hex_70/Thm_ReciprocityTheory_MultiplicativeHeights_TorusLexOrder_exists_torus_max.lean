-- Prove2me | Theorems.hex_9e.hex_70.Thm_ReciprocityTheory_MultiplicativeHeights_TorusLexOrder_exists_torus_max
-- name    : ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.exists_torus_max
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:03:02.181078+00:00
-- url     : https://prove2.me/theorems/9e70f7eb-9535-4874-beac-5c5f9f87fb3e
-- title:
--   Torus Lex Order: exists torus max
-- statement:
--   The Torus Lex Order construction uses the exists torus max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusLexC.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusLexC.lean#L89-L99

import Definitions.hex_1a.hex_81.Def_ReciprocityTheory_SemistableReduction_TorusLexB
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_SemistableReduction_TorusLexC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.TorusLexOrder
open MeasureTheory ComplexConjugate

theorem ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.exists_torus_max {ι : Type} [Fintype ι] (f : MvPolynomial ι ℂ) :
    ∃ θ₀ : ι → ℝ, ∀ θ, ‖MvPolynomial.eval (torusPoint θ) f‖ ≤
      ‖MvPolynomial.eval (torusPoint θ₀) f‖ := by sorry
