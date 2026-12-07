-- Prove2me | Theorems.hex_d8.hex_04.Thm_GlobalTheory_T_dual_weight_trace_formula
-- name    : GlobalTheory.T.dual_weight_trace_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:29:26.972901+00:00
-- url     : https://prove2.me/theorems/d804df56-82d5-50f5-9623-5b2befa0d990
-- title:
--   T: dual weight trace formula
-- statement:
--   The T construction uses the dual weight trace formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightTraceFormulaStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightTraceFormulaStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c2.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightTraceFormula
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_fa.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightTraceFormulaStatement
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_weight_trace_formula : ∀ {n : ℕ} (E : KMod n) (T : E.V →L[ℂ] E.V), (∀ k, T * E.ρ k = E.ρ k * T) → ∀ G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ), IsDualFam E G → ∃ F : Finset (Fin n → ℤ), (∀ ν ∈ F, Antitone ν) ∧ (∀ ν : Fin n → ℤ, Antitone ν → ν ∉ F → hwOf G (wtR ν) = ⊥) ∧ ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ), k.1 = diagonal z → Function.Injective z → LinearMap.trace ℂ (E.V →L[ℂ] ℂ) (dualT E (E.ρ k⁻¹ * T) : (E.V →L[ℂ] ℂ) →ₗ[ℂ] (E.V →L[ℂ] ℂ)) = ∑ ν ∈ F, trOn (hwOf G (wtR ν)) (dualT E T : (E.V →L[ℂ] ℂ) →ₗ[ℂ] (E.V →L[ℂ] ℂ)) * weylChar ν z := by sorry
