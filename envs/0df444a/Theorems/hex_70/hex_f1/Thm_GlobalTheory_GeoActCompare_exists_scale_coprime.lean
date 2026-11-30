-- Prove2me | Theorems.hex_70.hex_f1.Thm_GlobalTheory_GeoActCompare_exists_scale_coprime
-- name    : GlobalTheory.GeoActCompare.exists_scale_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:01.157006+00:00
-- url     : https://prove2.me/theorems/70f19826-5440-5864-8fc4-04469f483425
-- title:
--   Geo Act Compare: exists scale coprime
-- statement:
--   The Geo Act Compare construction uses the exists scale coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L118-L138

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors

theorem GlobalTheory.GeoActCompare.exists_scale_coprime {E : Type} [Field E] [NumberField E]
    (A : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) (hA : A ≠ 0) (M : ℕ) (hM : 0 < M) :
    ∃ (t a₀ : E) (m : NumberField.RingOfIntegers E), a₀ ∈ A ∧ (1 : E) = M * algebraMap _ E m + t * a₀ ∧
      ∀ a ∈ A, ∃ b : NumberField.RingOfIntegers E, t * a = algebraMap _ E b := by sorry
