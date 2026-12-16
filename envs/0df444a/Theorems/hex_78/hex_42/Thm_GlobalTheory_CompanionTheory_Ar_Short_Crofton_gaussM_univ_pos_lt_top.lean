-- Prove2me | Theorems.hex_78.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_gaussM_univ_pos_lt_top
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:14:49.479761+00:00
-- url     : https://prove2.me/theorems/7842f18c-97aa-5a81-af57-ca1c589460a2
-- title:
--   Crofton: gauss M univ pos lt top
-- statement:
--   The Crofton construction uses the gauss M univ pos lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianMatrixMeasurePosFinite.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianMatrixMeasurePosFinite.lean#L78-L84

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_f3.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PLeadBlockGaussTail
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top : ∀ m n : ℕ, 0 < gaussM m n Set.univ ∧ gaussM m n Set.univ < ⊤ := by sorry
