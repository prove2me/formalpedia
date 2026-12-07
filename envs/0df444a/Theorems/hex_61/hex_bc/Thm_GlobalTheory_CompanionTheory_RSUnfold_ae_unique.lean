-- Prove2me | Theorems.hex_61.hex_bc.Thm_GlobalTheory_CompanionTheory_RSUnfold_ae_unique
-- name    : GlobalTheory.CompanionTheory.RSUnfold.ae_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:09.801413+00:00
-- url     : https://prove2.me/theorems/61bce146-d49a-5868-8713-6f80d8825e45
-- title:
--   RSUnfold: ae unique
-- statement:
--   The RSUnfold construction uses the ae unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L365-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L365-L403

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.ae_unique {μ : Measure G2} {𝓕 : Set G2}
    (fd : IsFundamentalDomain (AdelicGLn.diagonal ℚ 2).range 𝓕 μ) :
    ∀ᵐ g ∂μ, ∑' γ : GL (Fin 2) ℚ, 𝓕.indicator (1 : G2 → ℝ≥0∞) (dia2 γ * g) = 1 := by sorry
