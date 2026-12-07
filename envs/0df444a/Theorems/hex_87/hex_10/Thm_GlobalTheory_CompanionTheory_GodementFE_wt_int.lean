-- Prove2me | Theorems.hex_87.hex_10.Thm_GlobalTheory_CompanionTheory_GodementFE_wt_int
-- name    : GlobalTheory.CompanionTheory.GodementFE.wt_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:58.912016+00:00
-- url     : https://prove2.me/theorems/8710edcc-ad05-5c0e-8ca2-ec7653bc18c8
-- title:
--   Godement FE: wt int
-- statement:
--   The Godement FE construction uses the wt int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L104-L121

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

theorem GlobalTheory.CompanionTheory.GodementFE.wt_int (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable (fun a : ℂˣ => ‖(a : ℂ)‖ ^ (2 * σ) * dd a) mulC := by sorry
