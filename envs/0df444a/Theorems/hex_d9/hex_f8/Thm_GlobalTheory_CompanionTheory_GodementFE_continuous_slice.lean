-- Prove2me | Theorems.hex_d9.hex_f8.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_slice
-- name    : GlobalTheory.CompanionTheory.GodementFE.continuous_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:45.302023+00:00
-- url     : https://prove2.me/theorems/d9f8db48-0694-5213-8495-50a4aaa14c15
-- title:
--   Godement FE: continuous slice
-- statement:
--   The Godement FE construction uses the continuous slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L219-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L219-L221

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

theorem GlobalTheory.CompanionTheory.GodementFE.continuous_slice (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x : ℂ) :
    Continuous fun u : ℂ => f ![x, u] := by sorry
