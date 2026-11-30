-- Prove2me | Theorems.hex_77.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:12.14204+00:00
-- url     : https://prove2.me/theorems/77b2d681-e809-57ac-a802-10ce28eb3ee6
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre eq smul of eqv Gen 394b66583480: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre eq smul of eqv Gen 394b66583480 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Heights Set segre eq smul of eqv Gen 394b66583480 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/SegreEqSmulOfEqvGen.lean#L27-L42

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480 {P : Ideal (MRing ι)} {z z' : mcPts P}
    (h : Relation.EqvGen (fun z z' : mcPts P ↦ ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧
      (z' : (Σ k, ι k) → ℂ) = fun p ↦ c p.1 * (z : (Σ k, ι k) → ℂ) p) z z') :
    ∃ t : ℂ, t ≠ 0 ∧ segre (z' : (Σ k, ι k) → ℂ) = t • segre (z : (Σ k, ι k) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«HeightsSet».«segre_eq_smul_of_eqvGen» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480
