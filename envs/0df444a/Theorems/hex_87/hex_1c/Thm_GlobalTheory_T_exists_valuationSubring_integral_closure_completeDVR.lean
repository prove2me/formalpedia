-- Prove2me | Theorems.hex_87.hex_1c.Thm_GlobalTheory_T_exists_valuationSubring_integral_closure_completeDVR
-- name    : GlobalTheory.T.exists_valuationSubring_integral_closure_completeDVR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:04:41.960533+00:00
-- url     : https://prove2.me/theorems/871cd6db-086b-48a1-a9b6-f985390da710
-- title:
--   T: exists valuation Subring integral closure complete DVR
-- statement:
--   The T construction uses the exists valuation Subring integral closure complete DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuationSubringIntegralClosureCompleteDVRStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuationSubringIntegralClosureCompleteDVRStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuationSubring_integral_closure_completeDVR : ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (ϖ : O), GlobalTheory.LN.ArcBase O ϖ → ∀ (F : Type) [Field F] [Algebra (FractionRing O) F] [Algebra O F] [IsScalarTower O (FractionRing O) F] [Algebra.IsAlgebraic (FractionRing O) F], ∃ S : ValuationSubring F, ∀ x, x ∈ S ↔ IsIntegral O x := by sorry
