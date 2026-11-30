-- Prove2me | Theorems.hex_6e.hex_0b.Thm_GlobalTheory_K5_exists_valuation_isInt
-- name    : GlobalTheory.K5.exists_valuation_isInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:38:59.828841+00:00
-- url     : https://prove2.me/theorems/6e0b6ec1-dc9f-58e5-b061-5719bd811bf9
-- title:
--   K5: exists valuation is Int
-- statement:
--   The K5 construction uses the exists valuation is Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGaloisInvariantValuationIntegersEqIntegral.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGaloisInvariantValuationIntegersEqIntegral.lean#L13-L37

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_7a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedIntegersAdicCompleteStatement
import Definitions.hex_3d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvrStatement
import Definitions.hex_26.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegralStatement
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.exists_valuation_isInt : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω],
    IsClo p Ω → ∃ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ IsInt p x) ∧
      (∀ (g : Gal p Ω) (x : Ω), v (g x) = v x) ∧ 0 < v (p : Ω) ∧ v (p : Ω) < 1 := by sorry
