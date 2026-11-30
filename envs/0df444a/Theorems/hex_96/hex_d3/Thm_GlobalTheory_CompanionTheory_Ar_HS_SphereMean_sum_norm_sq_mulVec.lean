-- Prove2me | Theorems.hex_96.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_sum_norm_sq_mulVec
-- name    : GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sum_norm_sq_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:45.780396+00:00
-- url     : https://prove2.me/theorems/96d32572-b320-4b5b-84ad-5f4cc7f81b94
-- title:
--   Sphere Mean: sum norm sq mul Vec
-- statement:
--   The Sphere Mean construction uses the sum norm sq mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L119-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L119-L128

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {N k : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sum_norm_sq_mulVec {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (x : Fin N → ℂ) :
    ∑ i, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by sorry
