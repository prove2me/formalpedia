-- Prove2me | Theorems.hex_c9.hex_16.Thm_GlobalTheory_CompanionTheory_SecToC_norm_tM_le
-- name    : GlobalTheory.CompanionTheory.SecToC.norm_tM_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:19.016922+00:00
-- url     : https://prove2.me/theorems/c916b292-fb28-5286-b683-0e77e190c7cd
-- title:
--   Sec To C: norm t M le
-- statement:
--   The Sec To C construction uses the norm t M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L175-L182

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.norm_tM_le (m : Matrix (Fin 3) (Fin 3) ℂ) (hm : ∀ i j, ‖m i j‖ ≤ 1) (p : E5) :
    ‖tM m p‖ ≤ 3 * ‖p‖ := by sorry
