-- Prove2me | Theorems.hex_cb.hex_49.Thm_GlobalTheory_CompanionTheory_GodementGaussK_gaussK_apply
-- name    : GlobalTheory.CompanionTheory.GodementGaussK.gaussK_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:04.804262+00:00
-- url     : https://prove2.me/theorems/cb490496-9c6e-5b2a-807a-36244db9bc95
-- title:
--   Godement Gauss K: gauss K apply
-- statement:
--   The Godement Gauss K construction uses the gauss K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L76-L83

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_fe.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementGaussK

theorem GlobalTheory.CompanionTheory.GodementGaussK.gaussK_apply (p : M23 × (Fin 2 → ℂ)) :
    gaussK p = Complex.exp (-(2 * Real.pi : ℂ) *
      ((∑ r, ∑ c, ‖p.1 r c‖ ^ 2 + ∑ a, ‖p.2 a‖ ^ 2 : ℝ) : ℂ)) := by sorry
