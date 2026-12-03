-- Prove2me | Theorems.hex_bc.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:56:22.446755+00:00
-- url     : https://prove2.me/theorems/bca18c26-0ef8-5752-9d05-54ab2df691a9
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm finite Twists degree form of first 195c60833ee5: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Heck
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm finite Twists degree form of first 195c60833ee5 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm finite Twists degree form of first 195c60833ee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L85-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L85-L100

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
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
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5
    (hL : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (P : ArithVariety n)
      (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P) (G : ChartForms D) (Γ : GenSystem P) (N : HermLine n), N.deg = D.deg →
        ∃ B : HermLine D.dims, B.deg = D.degB ∧ B.metric = hB G Γ N)
    (h : GroundTheory.Heights₂.Heights.SectionNorm.Statement) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SectionNorm».«finiteTwists_degree_form_of_first» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5
