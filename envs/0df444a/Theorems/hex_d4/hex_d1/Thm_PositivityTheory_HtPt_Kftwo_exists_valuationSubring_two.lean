-- Prove2me | Theorems.hex_d4.hex_d1.Thm_PositivityTheory_HtPt_Kftwo_exists_valuationSubring_two
-- name    : PositivityTheory.HtPt.Kftwo.exists_valuationSubring_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:51:49.944432+00:00
-- url     : https://prove2.me/theorems/d4d158fd-9848-50ab-889c-0577206027b5
-- title:
--   Kftwo: exists valuation Subring two
-- statement:
--   The Kftwo construction uses the exists valuation Subring two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoModel.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoModel.lean#L12-L22

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_5b.hex_b7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels Formalism.L2.Pj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo

theorem PositivityTheory.HtPt.Kftwo.exists_valuationSubring_two : ∃ W : ValuationSubring ℂ, ((2 : ℕ) : ℂ) ∈ W.nonunits := by sorry
