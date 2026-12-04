-- Prove2me | Theorems.hex_ba.hex_83.Thm_CrystallineSemistableComparison_narrow_of
-- name    : CrystallineSemistableComparison.narrow_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:22.915482+00:00
-- url     : https://prove2.me/theorems/ba831f84-2bad-5671-8551-3d67588392b3
-- title:
--   Crystalline Semistable Comparison: narrow of
-- statement:
--   The Crystalline Semistable Comparison construction uses the narrow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/Development.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/Development.lean#L67-L79

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_e2.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_HodgeTateFromSandwich
import Definitions.hex_7a.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst GlobalTheory.LogCris
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.narrow_of (h1 : PeriodRingFacts) (h2 : BcrisRegularPeriodRing) (h2' : BstRegularPeriodRing) (h3 : ComparisonPairing) (h4 : ComparisonInjectiveStrict) (h5 : ComparisonAdmissible) (h6 : EtaleSideSmoothAndSemistable)
    (hI : ZIn) (hS : SeamS) (hA : SeamAll) : CstNarrow ∧ DeRhamComparisonSemistable := by sorry
