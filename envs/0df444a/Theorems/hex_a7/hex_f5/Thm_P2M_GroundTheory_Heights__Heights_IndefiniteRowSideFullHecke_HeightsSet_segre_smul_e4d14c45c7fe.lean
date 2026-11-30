-- Prove2me | Theorems.hex_a7.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_smul_e4d14c45c7fe
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_smul_e4d14c45c7fe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:30:40.580224+00:00
-- url     : https://prove2.me/theorems/a7f57a26-3d7a-5f1d-bbdf-89f7ead2152a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre smul e4d14c45c7fe: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre smul e4d14c
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre smul e4d14c45c7fe construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre smul e4d14c45c7fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L20-L23

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_smul_e4d14c45c7fe (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    segre (fun p ↦ c p.1 * z p) = (∏ k, c k) • segre z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«HeightsSet».«segre_smul» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_smul_e4d14c45c7fe
