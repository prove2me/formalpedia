-- Prove2me | Theorems.hex_4f.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_norm_phi
-- name    : GlobalTheory.CompanionTheory.Ar.HS.SphereMean.norm_phi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:45.897954+00:00
-- url     : https://prove2.me/theorems/4fecc917-d94e-5ed7-a50f-acd40f5f515f
-- title:
--   Sphere Mean: norm phi
-- statement:
--   The Sphere Mean construction uses the norm phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L147-L153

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

theorem GlobalTheory.CompanionTheory.Ar.HS.SphereMean.norm_phi (h : HermNorm N) {B C : Matrix (Fin N) (Fin N) ℂ} (h1 : C * B = 1) (h2 : B * C = 1)
    (hU : (h.mat * B)ᴴ * (h.mat * B) = 1) (z : Fin k → EuclideanSpace ℂ (Fin N)) (i : Fin k) :
    h.norm (fun j => phi B C h1 h2 z (i, j)) = ‖z i‖ := by sorry
