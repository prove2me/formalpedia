-- Prove2me | Theorems.hex_a1.hex_eb.Thm_GlobalTheory_CompanionTheory_NormGauss_uAvg
-- name    : GlobalTheory.CompanionTheory.NormGauss.uAvg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:24.426798+00:00
-- url     : https://prove2.me/theorems/a1ebf45b-ee75-5531-a65e-d4e0dfb731d9
-- title:
--   Norm Gauss: u Avg
-- statement:
--   The Norm Gauss construction uses the u Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticUniformizerOrder.lean#L205-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticUniformizerOrder.lean#L205-L235

import Mathlib
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep Ad3.K.GL2LocalData
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.NormGauss.uAvg {χ : AddChar K Circle} (hχ : IsStd χ) (a : K) :
    ∫ x, (χ (a * x) : ℂ) * uInd x ∂haarIntegers K =
      intInd a - (residueCard K : ℂ)⁻¹ * intInd ((unifUnit K : K) * a) := by sorry
