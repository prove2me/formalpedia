-- Prove2me | Theorems.hex_7c.hex_23.Thm_GlobalTheory_CompanionTheory_GodementFE_integral_comp_mul
-- name    : GlobalTheory.CompanionTheory.GodementFE.integral_comp_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:21.347124+00:00
-- url     : https://prove2.me/theorems/7c23fdc8-38ea-56ef-915c-21c9a870a8cd
-- title:
--   Godement FE: integral comp mul
-- statement:
--   The Godement FE construction uses the integral comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L173-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L173-L192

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

theorem GlobalTheory.CompanionTheory.GodementFE.integral_comp_mul (t : ℂ) (ht : t ≠ 0) (g : ℂ → ℂ) :
    ∫ y : ℂ, g (t * y) = (((‖t‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∫ u : ℂ, g u := by sorry
