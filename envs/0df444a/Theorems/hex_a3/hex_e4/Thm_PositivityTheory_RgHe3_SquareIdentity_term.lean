-- Prove2me | Theorems.hex_a3.hex_e4.Thm_PositivityTheory_RgHe3_SquareIdentity_term
-- name    : PositivityTheory.RgHe3.SquareIdentity.term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:28:42.973357+00:00
-- url     : https://prove2.me/theorems/a3e4a8c9-69a1-54ce-b500-48c9df181925
-- title:
--   Square Identity: term
-- statement:
--   The Square Identity construction uses the term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L30-L32

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.SquareIdentity
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.SquareIdentity.term (hU : IsInfUnitary ε E) (a b : Fin n) (x : M) :
    (⟪(E a b * E b a) x, x⟫_ℂ).re = (if ε a = ε b then (1 : ℝ) else -1) * ‖E b a x‖ ^ 2 := by sorry
