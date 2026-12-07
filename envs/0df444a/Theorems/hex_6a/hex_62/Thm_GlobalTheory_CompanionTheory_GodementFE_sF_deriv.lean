-- Prove2me | Theorems.hex_6a.hex_62.Thm_GlobalTheory_CompanionTheory_GodementFE_sF_deriv
-- name    : GlobalTheory.CompanionTheory.GodementFE.sF_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:31.651582+00:00
-- url     : https://prove2.me/theorems/6a622a94-3200-553b-b768-16759b179d59
-- title:
--   Godement FE: s F deriv
-- statement:
--   The Godement FE construction uses the s F deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L388-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L388-L413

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

theorem GlobalTheory.CompanionTheory.GodementFE.sF_deriv (f : SchwartzMap (Fin 2 → ℂ) ℂ) (e x ξ : ℂ) :
    sF (LineDeriv.lineDerivOp (![0, e] : Fin 2 → ℂ) f) x ξ =
      -(4 * Real.pi * Complex.I * (e * ξ).re) * sF f x ξ := by sorry
