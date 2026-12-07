-- Prove2me | Theorems.hex_7b.hex_ce.Thm_GlobalTheory_CompanionTheory_NormGauss_selfDual_std
-- name    : GlobalTheory.CompanionTheory.NormGauss.selfDual_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:02.366071+00:00
-- url     : https://prove2.me/theorems/7bcea05b-7e4b-58bf-b44c-86318f2ecd81
-- title:
--   Norm Gauss: self Dual std
-- statement:
--   The Norm Gauss construction uses the self Dual std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticUniformizerOrder.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticUniformizerOrder.lean#L29-L32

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
variable [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.NormGauss.selfDual_std {ψ : AddChar K Circle} (hψ : IsStd ψ) : GroundTheory.LocalField.selfDualMeasure ψ = haarIntegers K := by sorry
