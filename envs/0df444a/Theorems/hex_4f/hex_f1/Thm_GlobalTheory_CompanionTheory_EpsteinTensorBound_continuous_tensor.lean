-- Prove2me | Theorems.hex_4f.hex_f1.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_continuous_tensor
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.continuous_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:42.89313+00:00
-- url     : https://prove2.me/theorems/4ff150e2-05e5-58ef-8b1e-9482e86d1cc1
-- title:
--   Epstein Tensor Bound: continuous tensor
-- statement:
--   The Epstein Tensor Bound construction uses the continuous tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L119-L126

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.continuous_tensor (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) {g : (Fin 2 → Af) → ℂ}
    (hg : g ∈ finiteSchwartzBruhat2 ℚ) : Continuous (schwartzBruhatTensor2 φ g) := by sorry
