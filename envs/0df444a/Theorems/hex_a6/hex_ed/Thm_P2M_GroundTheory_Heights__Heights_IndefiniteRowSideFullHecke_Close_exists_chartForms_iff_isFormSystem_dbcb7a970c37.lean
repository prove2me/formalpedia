-- Prove2me | Theorems.hex_a6.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_chartForms_iff_isFormSystem_dbcb7a970c37
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_chartForms_iff_isFormSystem_dbcb7a970c37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:22.079214+00:00
-- url     : https://prove2.me/theorems/a6ed0511-72b9-5c38-aebf-0674328d0fc0
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists chart Forms iff is Form System dbcb7a970c37: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close ex
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists chart Forms iff is Form System dbcb7a970c37 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists chart Forms iff is Form System dbcb7a970c37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L147-L154

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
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
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_chartForms_iff_isFormSystem_dbcb7a970c37 (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P) (d : ι → ℕ)
    (g : ((k : ι) → Fin (n k + 1)) → Fin (D.m + 1) → MvPolynomial (Coord n) ℤ) :
    (∃ G : ChartForms D, G.d = d ∧ G.g = g) ↔ (toObjects D).IsFormSystem d g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«exists_chartForms_iff_isFormSystem» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_chartForms_iff_isFormSystem_dbcb7a970c37
