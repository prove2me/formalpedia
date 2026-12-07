-- Prove2me | Theorems.hex_72.hex_b5.Thm_GlobalTheory_CompanionTheory_GodementFE_slice_psi_int
-- name    : GlobalTheory.CompanionTheory.GodementFE.slice_psi_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:11.479187+00:00
-- url     : https://prove2.me/theorems/72b58441-eba6-5f34-8861-0f7732853a83
-- title:
--   Godement FE: slice psi int
-- statement:
--   The Godement FE construction uses the slice psi int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L328-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L328-L332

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

theorem GlobalTheory.CompanionTheory.GodementFE.slice_psi_int (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ) :
    Integrable fun u : ℂ => f ![x, u] * psiC (-(u * ξ)) := by sorry
