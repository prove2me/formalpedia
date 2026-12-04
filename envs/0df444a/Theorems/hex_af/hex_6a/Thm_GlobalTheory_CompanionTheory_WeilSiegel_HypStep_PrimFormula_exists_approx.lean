-- Prove2me | Theorems.hex_af.hex_6a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimFormula_exists_approx
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.exists_approx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:58:00.857673+00:00
-- url     : https://prove2.me/theorems/af6ae46c-f66f-5629-b94c-7c309b0aef31
-- title:
--   Prim Formula: exists approx
-- statement:
--   The Prim Formula construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L34-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L34-L69

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.exists_approx {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f : α → ℝ≥0∞)
    (hf : Measurable f) :
    ∃ g : ℕ → α → ℝ≥0∞, (∀ k, Measurable (g k)) ∧ (∀ x, Monotone fun k => g k x) ∧
      (∀ x, ⨆ k, g k x = f x) ∧ ∀ k, ∫⁻ x, g k x ∂μ ≠ ⊤ := by sorry
