-- Prove2me | Theorems.hex_c0.hex_e4.Thm_PositivityTheory_RgHe3_SquareIdentity_adjSign_sq
-- name    : PositivityTheory.RgHe3.SquareIdentity.adjSign_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:58.410727+00:00
-- url     : https://prove2.me/theorems/c0e4a51e-af54-5ef5-9841-8418371890f7
-- title:
--   Square Identity: adj Sign sq
-- statement:
--   The Square Identity construction uses the adj Sign sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L18-L19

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

theorem PositivityTheory.RgHe3.SquareIdentity.adjSign_sq (a b : Fin n) : adjSign ε a b * adjSign ε a b = 1 := by sorry
