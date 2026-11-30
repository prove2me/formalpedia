-- Prove2me | Theorems.hex_58.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_map_normalised
-- name    : GlobalTheory.CompanionTheory.Ar.HS.SphereMean.map_normalised
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:51.426643+00:00
-- url     : https://prove2.me/theorems/5888255a-0006-4c63-9fa4-924519157ba0
-- title:
--   Sphere Mean: map normalised
-- statement:
--   The Sphere Mean construction uses the map normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L104-L111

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
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem GlobalTheory.CompanionTheory.Ar.HS.SphereMean.map_normalised {f : X → Y} (hf : MeasurableEmbedding f) {μ : Measure X} {ν : Measure Y}
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha1 : a ≠ ⊤) (hmap : μ.map f = a • ν) (s : Set Y) :
    ((μ (f ⁻¹' s))⁻¹ • μ.restrict (f ⁻¹' s)).map f = (ν s)⁻¹ • ν.restrict s := by sorry
