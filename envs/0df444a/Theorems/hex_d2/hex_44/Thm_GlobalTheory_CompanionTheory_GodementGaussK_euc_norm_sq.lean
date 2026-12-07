-- Prove2me | Theorems.hex_d2.hex_44.Thm_GlobalTheory_CompanionTheory_GodementGaussK_euc_norm_sq
-- name    : GlobalTheory.CompanionTheory.GodementGaussK.euc_norm_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:05.633+00:00
-- url     : https://prove2.me/theorems/d2440487-be84-51ef-9117-19e052379b83
-- title:
--   Godement Gauss K: euc norm sq
-- statement:
--   The Godement Gauss K construction uses the euc norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeGaussian.lean#L60-L70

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

theorem GlobalTheory.CompanionTheory.GodementGaussK.euc_norm_sq (p : M23 × (Fin 2 → ℂ)) :
    ‖euc p‖ ^ 2 = 2 * (∑ r, ∑ c, ‖p.1 r c‖ ^ 2 + ∑ a, ‖p.2 a‖ ^ 2) := by sorry
