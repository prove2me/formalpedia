-- Prove2me | Theorems.hex_5f.hex_89.Thm_GlobalTheory_TorsionAbscissa_Rel_variableChange
-- name    : GlobalTheory.TorsionAbscissa.Rel.variableChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:50.49094+00:00
-- url     : https://prove2.me/theorems/5f8923f4-16bf-5f33-bd28-5ab713360c43
-- title:
--   Rel: variable Change
-- statement:
--   The Rel construction uses the variable Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L36-L56

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_a0.hex_9f.Thm_GlobalTheory_HasRationalTorsion_variableChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa

theorem GlobalTheory.TorsionAbscissa.Rel.variableChange {K : Type*} [CommRing K] {W : WeierstrassCurve K}
    (C : WeierstrassCurve.VariableChange K) {X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄ : K}
    (h : Rel W X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄) :
    ((C.u⁻¹ : Kˣ) ^ 2 * (X₃ - C.r * Z₃) * Z₄ + (C.u⁻¹ : Kˣ) ^ 2 * (X₄ - C.r * Z₄) * Z₃) *
        prodF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ =
      (C.u⁻¹ : Kˣ) ^ 2 * (X₃ - C.r * Z₃) * ((C.u⁻¹ : Kˣ) ^ 2 * (X₄ - C.r * Z₄)) *
        sumF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ := by sorry
