-- Prove2me | Theorems.hex_90.hex_f6.Thm_PositivityTheory_RgHe3_AscentPotential_nsq_le_of_eig
-- name    : PositivityTheory.RgHe3.AscentPotential.nsq_le_of_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:21.627134+00:00
-- url     : https://prove2.me/theorems/90f64c82-0cfd-5811-b9fd-1d313ad05c78
-- title:
--   Ascent Potential: nsq le of eig
-- statement:
--   The Ascent Potential construction uses the nsq le of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootDotNonnegativity/AscentOfSquareIdentity.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootDotNonnegativity/AscentOfSquareIdentity.lean#L16-L37

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_a0.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootDotNonnegativity_AscentOfSquareIdentity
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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.AscentPotential
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem PositivityTheory.RgHe3.AscentPotential.nsq_le_of_eig (hS : SqId) {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E)
    (hU : IsInfUnitary ε E) {ω : Fin n → ℝ} {κ : ℝ} {w : M} (hw0 : w ≠ 0) (hwt : IsWt E ω w)
    (hc : casimirK ε E w = (κ : ℂ) • w) : nsq ω ≤ κ := by sorry
