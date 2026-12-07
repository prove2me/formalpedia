-- Prove2me | Theorems.hex_c8.hex_4c.Thm_GlobalTheory_CompanionTheory_GodementFE_psi_line
-- name    : GlobalTheory.CompanionTheory.GodementFE.psi_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:13.330036+00:00
-- url     : https://prove2.me/theorems/c84cef42-9518-5598-b927-be7971810a69
-- title:
--   Godement FE: psi line
-- statement:
--   The Godement FE construction uses the psi line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L350-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L350-L373

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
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

theorem GlobalTheory.CompanionTheory.GodementFE.psi_line (e ξ u : ℂ) :
    HasLineDerivAt ℝ (fun u : ℂ => psiC (-(u * ξ)))
      (4 * Real.pi * Complex.I * (e * ξ).re * psiC (-(u * ξ))) u e := by sorry
