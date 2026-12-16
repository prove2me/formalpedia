-- Prove2me | Theorems.hex_b4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_fubini_study_sum_crofton
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.fubini_study_sum_crofton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:13:31.810406+00:00
-- url     : https://prove2.me/theorems/b4704750-8c9d-538c-a5c3-67e0c47d6949
-- title:
--   Crofton: fubini study sum crofton
-- statement:
--   The Crofton construction uses the fubini study sum crofton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralFubiniStudySumCone.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IntegralFubiniStudySumCone.lean#L15-L52

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaFibreSumStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Definitions.hex_18.hex_56.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LogGapMeasurableScaleStableStatement
import Definitions.hex_7b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNormStatement
import Definitions.hex_ed.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegralStatement
import Definitions.hex_3d.hex_49.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.fubini_study_sum_crofton {n e δ : ℕ} (h : HermNorm n) (u : Fin n → ℂ)
    (S : Set (EuclideanSpace ℂ (Fin n))) (π : Fin (e + 1) → Fin n → ℂ)
    (hc : (fibrePts S π).encard = δ)
    (hs : ∑' y : fibrePts S π, logGap h u y < ⊤) :
    (∑' y : fibrePts S π, logGap h u y).toReal = δ * Real.log (h.norm u) - fsSum h u S π := by sorry
