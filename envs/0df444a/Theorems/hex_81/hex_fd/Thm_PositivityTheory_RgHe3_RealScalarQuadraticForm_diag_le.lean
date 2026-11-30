-- Prove2me | Theorems.hex_81.hex_fd.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_diag_le
-- name    : PositivityTheory.RgHe3.RealScalarQuadraticForm.diag_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:15.011623+00:00
-- url     : https://prove2.me/theorems/81fda516-b890-402c-b740-5077d455e5ea
-- title:
--   Real Scalar Quadratic Form: diag le
-- statement:
--   The Real Scalar Quadratic Form construction uses the diag le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealScalarParts/PartsOfSquareIdentity.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealScalarParts/PartsOfSquareIdentity.lean#L45-L53

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_79.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealScalarParts_PartsOfSquareIdentity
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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.RealScalarQuadraticForm
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.RealScalarQuadraticForm.diag_le {ν : Fin n → ℝ} {y : M} (hwt : IsWt E ν y) :
    nsq ν * ‖y‖ ^ 2 ≤ ∑ a, ∑ b ∈ univ.filter (fun b => ε b = ε a), ‖E a b y‖ ^ 2 := by sorry
