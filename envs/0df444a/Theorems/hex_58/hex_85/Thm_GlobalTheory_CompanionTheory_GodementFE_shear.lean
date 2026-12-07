-- Prove2me | Theorems.hex_58.hex_85.Thm_GlobalTheory_CompanionTheory_GodementFE_shear
-- name    : GlobalTheory.CompanionTheory.GodementFE.shear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:34.249463+00:00
-- url     : https://prove2.me/theorems/5885c0b0-43f0-568d-b976-ed000051cb2b
-- title:
--   Godement FE: shear
-- statement:
--   The Godement FE construction uses the shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L142-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L142-L155

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.shear (H : ℂˣ × ℂˣ → ℂ) (hH : Integrable H (mulC.prod mulC)) :
    ∫ a, ∫ t, H (t * a, t⁻¹) ∂mulC ∂mulC = ∫ x, ∫ ξ, H (x, ξ) ∂mulC ∂mulC := by sorry
