-- Prove2me | Theorems.hex_bf.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_log_norm_sub_fsSum_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.log_norm_sub_fsSum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:31:27.904229+00:00
-- url     : https://prove2.me/theorems/bf3512c1-50cc-5207-bc1b-e2c3beb3e4d2
-- title:
--   Crofton: log norm sub fs Sum eq
-- statement:
--   The Crofton construction uses the log norm sub fs Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMinusConeIntegralIndep.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMinusConeIntegralIndep.lean#L15-L39

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_ec.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumConeStatement
import Definitions.hex_68.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroupsStatement
import Definitions.hex_17.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRowsStatement
import Definitions.hex_4e.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecializationStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Definitions.hex_dc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndep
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

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.log_norm_sub_fsSum_eq {n e : ℕ} (h : HermNorm n) (u : Fin n → ℂ)
    (S : Set (EuclideanSpace ℂ (Fin n))) (π : Fin (e + 1) → Fin n → ℂ) (c z : ℂ)
    (hfin : (fibrePts S π).Finite) (hc : c ≠ 0)
    (hz : z = c * ∏ᶠ y ∈ fibrePts S π, ∑ j, u j * h.pointOf y j) (hz0 : z ≠ 0) :
    Real.log ‖z‖ - fsSum h u S π = Real.log ‖c‖ + ∑ y ∈ hfin.toFinset, Real.log ‖y‖ := by sorry
