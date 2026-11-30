-- Prove2me | Theorems.hex_7e.hex_0d.Thm_GlobalTheory_SmGL_CuspSegment_unipRad_intervals_le
-- name    : GlobalTheory.SmGL.CuspSegment.unipRad_intervals_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:20.584643+00:00
-- url     : https://prove2.me/theorems/7e0dec51-f345-5c29-8c8f-72cc4c42fce5
-- title:
--   Cusp Segment: unip Rad intervals le
-- statement:
--   The Cusp Segment construction uses the unip Rad intervals le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L29-L43

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CuspSegment
variable {R : Type} [CommRing R]

theorem GlobalTheory.SmGL.CuspSegment.unipRad_intervals_le (l d : ℕ) : unipRad R (intervals l d) ≤ unipB R (Fin (l * d)) := by sorry
