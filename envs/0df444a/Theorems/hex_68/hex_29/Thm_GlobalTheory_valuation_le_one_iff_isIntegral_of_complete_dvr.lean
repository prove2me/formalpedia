-- Prove2me | Theorems.hex_68.hex_29.Thm_GlobalTheory_valuation_le_one_iff_isIntegral_of_complete_dvr
-- name    : GlobalTheory.valuation_le_one_iff_isIntegral_of_complete_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:40.012023+00:00
-- url     : https://prove2.me/theorems/6829441e-e829-4d66-a1f8-a8f3c79b1cbd
-- title:
--   Global Theory: valuation le one iff is Integral of complete dvr
-- statement:
--   The Global Theory construction uses the valuation le one iff is Integral of complete dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationLeOneIffIsIntegralOfCompleteDvr.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationLeOneIffIsIntegralOfCompleteDvr.lean#L8-L35

import Mathlib
import Definitions.hex_f7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvrStatement
import Definitions.hex_b4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtensionStatement
import Definitions.hex_ef.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory

theorem GlobalTheory.valuation_le_one_iff_isIntegral_of_complete_dvr :
    ∀ (R Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field Ω] [Algebra R Ω]
      [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) →
      ∃ v : Valuation Ω ℝ≥0, ∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x := by sorry
