-- Prove2me | Theorems.hex_70.hex_41.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_spanFor_subsingleton
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.spanFor_subsingleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:03.00675+00:00
-- url     : https://prove2.me/theorems/70415dd3-ba68-5cce-9a81-0ed28f65632b
-- title:
--   Prism Span: span For subsingleton
-- statement:
--   The Prism Span construction uses the span For subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanForSubsingleton.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanForSubsingleton.lean#L22-L43

import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Definitions.hex_47.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.spanFor_subsingleton (G : Type) [Group G] [Subsingleton G] : SpanFor G := by sorry
