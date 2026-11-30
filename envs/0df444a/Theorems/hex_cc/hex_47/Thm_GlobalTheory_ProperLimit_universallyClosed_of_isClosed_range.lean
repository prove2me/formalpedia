-- Prove2me | Theorems.hex_cc.hex_47.Thm_GlobalTheory_ProperLimit_universallyClosed_of_isClosed_range
-- name    : GlobalTheory.ProperLimit.universallyClosed_of_isClosed_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:27:09.82913+00:00
-- url     : https://prove2.me/theorems/cc47a630-b6d9-5b1a-9f65-a0077e35df2f
-- title:
--   Proper Limit: universally Closed of is Closed range
-- statement:
--   The Proper Limit construction uses the universally Closed of is Closed range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L65-L74

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit

theorem GlobalTheory.ProperLimit.universallyClosed_of_isClosed_range {Y P : Scheme.{0}} {q : Y ⟶ P} (H : ∀ y, GoodAt q y)
    (h : IsClosed (Set.range q)) : UniversallyClosed q := by sorry
