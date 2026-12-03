-- Prove2me | Theorems.hex_87.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:56:22.159876+00:00
-- url     : https://prove2.me/theorems/8709fc0d-99be-5028-b8d7-ceb60374da6d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone new Coord mul 10dc4e7ccd2b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Sec
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone new Coord mul 10dc4e7ccd2b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone new Coord mul 10dc4e7ccd2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L24-L29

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b (D : GroundTheory.Heights₂.Heights.AddBlockData P) (w : Cone D.extSizes ℂ)
    (j : Fin (D.size + 1)) (f : MvPolynomial (Coord n) ℤ) :
    evalCone w (X (D.newCoord j) * D.liftOld f) = D.newPart w j * evalCone (D.basePart₂ w) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SectionNorm».«evalCone_newCoord_mul» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
