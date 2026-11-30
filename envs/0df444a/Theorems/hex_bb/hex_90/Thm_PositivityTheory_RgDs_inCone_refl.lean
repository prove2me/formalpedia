-- Prove2me | Theorems.hex_bb.hex_90.Thm_PositivityTheory_RgDs_inCone_refl
-- name    : PositivityTheory.RgDs.inCone_refl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:57.863231+00:00
-- url     : https://prove2.me/theorems/bb9003f8-ae13-5349-bb17-ee7d6a95af66
-- title:
--   Rg Ds: in Cone refl
-- statement:
--   The Rg Ds construction uses the in Cone refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/InConeRefl.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/InConeRefl.lean#L17-L17

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_79.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_ExplicitFunctionSquareIntegrable
import Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open PositivityTheory PositivityTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem PositivityTheory.RgDs.inCone_refl (abelian₂ : Fin n → ℝ) : InCone abelian₂ abelian₂ := by sorry
