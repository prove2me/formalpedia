-- Prove2me | Theorems.hex_c6.hex_b3.Thm_GlobalTheory_CompanionTheory_WmFE_jj_ne
-- name    : GlobalTheory.CompanionTheory.WmFE.jj_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:13.97072+00:00
-- url     : https://prove2.me/theorems/c6b3dc53-ca3e-5ee6-8dac-59584ebf9a8c
-- title:
--   Wm FE: jj ne
-- statement:
--   The Wm FE construction uses the jj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L71-L76

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WmFE

theorem GlobalTheory.CompanionTheory.WmFE.jj_ne {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det ≠ 0) : jj g ≠ 0 := by sorry
