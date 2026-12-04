-- Prove2me | Theorems.hex_d1.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_of_fin_fee48b73a058
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_of_fin_fee48b73a058
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:44.538661+00:00
-- url     : https://prove2.me/theorems/d1352593-c9e7-5d88-bda4-cf1b0cae507d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension of fin fee48b73a058: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Se
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension of fin fee48b73a058 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension of fin fee48b73a058 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchFillDimension.lean#L63-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchFillDimension.lean#L63-L125

import Mathlib
import Definitions.hex_b6.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchFillDimension
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
import Definitions.hex_db.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCriticalImageNull
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_2b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchFillDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.BranchFillDimension

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_of_fin_fee48b73a058 (hHF : HolomorphicFibreInfinite.Statement) (n : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (h : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) (k : ℕ) (r : ℝ) (φ : (Fin k → ℂ) → Fin n → ℂ)
    (B : Set (Fin n → ℂ)) (hJ : J.IsPrime) (hh : h ∉ J) (hw : w ∈ zeroLocus J)
    (hφd : DifferentiableOn ℂ φ (Metric.ball 0 r)) (hφi : Set.InjOn φ (Metric.ball 0 r))
    (hφm : Set.MapsTo φ (Metric.ball 0 r) (zeroLocus J)) (hB : B ∈ 𝓝 w)
    (hcov : (zeroLocus J ∩ B) \ {z | eval z h = 0} ⊆ φ '' Metric.ball 0 r) :
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = (k : ℕ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«BranchFillDimension».«of_fin» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_of_fin_fee48b73a058
