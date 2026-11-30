-- Prove2me | Theorems.hex_d6.hex_75.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_left_inv
-- name    : PositivityTheory.RgHe3.CasimirBoundOperators.left_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:30:46.737165+00:00
-- url     : https://prove2.me/theorems/d6756b92-d1a3-56bb-9abd-9c83044f7482
-- title:
--   Casimir Bound Operators: left inv
-- statement:
--   The Casimir Bound Operators construction uses the left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L104-L107

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {n : ℕ} {ε : Fin n → Bool}

theorem PositivityTheory.RgHe3.CasimirBoundOperators.left_inv {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) : (Jm ε * gᴴ * Jm ε) * g = 1 := by sorry
