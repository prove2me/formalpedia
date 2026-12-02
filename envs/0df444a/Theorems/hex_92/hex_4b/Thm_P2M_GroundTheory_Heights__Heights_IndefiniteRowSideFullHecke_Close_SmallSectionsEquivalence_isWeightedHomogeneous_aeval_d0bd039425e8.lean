-- Prove2me | Theorems.hex_92.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_isWeightedHomogeneous_aeval_d0bd039425e8
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_isWeightedHomogeneous_aeval_d0bd039425e8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:28:49.138697+00:00
-- url     : https://prove2.me/theorems/924bba01-9021-5bc7-9cab-af86b99c736d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence is Weighted Homogeneous aeval d0bd039425e8: P2 M Ground Theory Heights  Heights Indefinite Row Side
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence is Weighted Homogeneous aeval d0bd039425e8 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Small Sections Equivalence is Weighted Homogeneous aeval d0bd039425e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MemChartRingZOfMemChartRing.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MemChartRingZOfMemChartRing.lean#L55-L68

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_isWeightedHomogeneous_aeval_d0bd039425e8 {σ : Type*} {F : MvPolynomial σ ℤ} {τ : ℕ}
    (hF : F.IsHomogeneous τ) {g : σ → MvPolynomial (Coord n) ℤ} {δ : ι → ℕ}
    (hg : ∀ j, IsWeightedHomogeneous (coordDeg n) (g j) δ) :
    IsWeightedHomogeneous (coordDeg n) (aeval g F) (τ • δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SmallSectionsEquivalence».«isWeightedHomogeneous_aeval» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_isWeightedHomogeneous_aeval_d0bd039425e8
