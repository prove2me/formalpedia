-- Prove2me | Theorems.hex_6d.hex_1d.Thm_GlobalTheory_T_exists_valuationSubring_pullback_integral_elements
-- name    : GlobalTheory.T.exists_valuationSubring_pullback_integral_elements
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:37.187285+00:00
-- url     : https://prove2.me/theorems/6d1d3f24-b0d7-5c6c-8ec2-81d99742a473
-- title:
--   T: exists valuation Subring pullback integral elements
-- statement:
--   The T construction uses the exists valuation Subring pullback integral elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringPullbackIntegralElementsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringPullbackIntegralElementsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringPullbackIntegralElements
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_78.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringPullbackIntegralElementsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuationSubring_pullback_integral_elements : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, ∃ B : ValuationSubring Ω, ((p : ℕ) : Ω) ∈ B.nonunits ∧ ∀ x, x ∈ B ↔ IsInt p (j x) := by sorry
