-- Prove2me | Theorems.hex_51.hex_35.Thm_P2M_GlobalTheory_CompanionTheory_GodementFE_schw_bound__34ea179fb844
-- name    : P2M_GlobalTheory_CompanionTheory_GodementFE_schw_bound__34ea179fb844
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:37.860476+00:00
-- url     : https://prove2.me/theorems/513557fe-19f7-5fe3-8f33-661e06e8a207
-- title:
--   P2 M Global Theory Companion Theory Godement FE schw bound  34ea179fb844: P2 M Global Theory Companion Theory Godement FE schw bound  34ea179fb844
-- statement:
--   The P2 M Global Theory Companion Theory Godement FE schw bound  34ea179fb844 construction uses the P2 M Global Theory Companion Theory Godement FE schw bound  34ea179fb844 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L202-L210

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

theorem P2M_GlobalTheory_CompanionTheory_GodementFE_schw_bound__34ea179fb844 (f : SchwartzMap (Fin 2 → ℂ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : ℂ, ‖f ![x, u]‖ ≤ C * (dd x * dd u) := by sorry

alias «GlobalTheory».«CompanionTheory».«GodementFE».«schw_bound'» := P2M_GlobalTheory_CompanionTheory_GodementFE_schw_bound__34ea179fb844
