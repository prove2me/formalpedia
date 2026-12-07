-- Prove2me | Theorems.hex_5e.hex_bf.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_inner_tri
-- name    : GlobalTheory.CompanionTheory.GodementFE.norm_inner_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:52.685078+00:00
-- url     : https://prove2.me/theorems/5ebf6cbc-e0cf-5e6a-a390-a25b6b30d2fa
-- title:
--   Godement FE: norm inner tri
-- statement:
--   The Godement FE construction uses the norm inner tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerGL2LeIntegral.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerGL2LeIntegral.lean#L33-L48

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.norm_inner_tri (g : (Fin 2 → ℂ) → ℂ) (a b d : ℂ) (hd : d ≠ 0) :
    ‖∫ y : ℂ, g ![a, b + d * y] * psiC (-y)‖ = (‖d‖ ^ 2)⁻¹ * ‖sF g a d⁻¹‖ := by sorry
