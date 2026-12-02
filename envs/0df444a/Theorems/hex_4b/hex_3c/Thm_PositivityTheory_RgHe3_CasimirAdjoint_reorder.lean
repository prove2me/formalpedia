-- Prove2me | Theorems.hex_4b.hex_3c.Thm_PositivityTheory_RgHe3_CasimirAdjoint_reorder
-- name    : PositivityTheory.RgHe3.CasimirAdjoint.reorder
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:16.739764+00:00
-- url     : https://prove2.me/theorems/4b3c5230-cba7-5b07-ab82-06e8643a9fff
-- title:
--   Casimir Adjoint: reorder
-- statement:
--   The Casimir Adjoint construction uses the reorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirAdjoint/CasimirAdjointHolds.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirAdjoint/CasimirAdjointHolds.lean#L27-L37

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_2b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirAdjoint_CasimirAdjointHolds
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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirAdjoint

theorem PositivityTheory.RgHe3.CasimirAdjoint.reorder {ι X : Type} [Fintype ι] [AddCommMonoid X] (F : ι → ι → ι → ι → ι → ι → X) :
    ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, F a b c d e f = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, F a b c d e f := by sorry
