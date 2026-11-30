-- Prove2me | Theorems.hex_6a.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isFormSystem_iff_exists_chartForms_c69d37166aca
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isFormSystem_iff_exists_chartForms_c69d37166aca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:26.460131+00:00
-- url     : https://prove2.me/theorems/6acbe4d6-5f75-5397-bcdd-13fff4844f76
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Form System iff exists chart Forms c69d37166aca: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Form System iff exists chart Forms c69d37166aca construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Form System iff exists chart Forms c69d37166aca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L138-L145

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isFormSystem_iff_exists_chartForms_c69d37166aca (D : Heights.AddBlockData P) (d : ι → ℕ)
    (g : ((k : ι) → Fin (n k + 1)) → Fin (D.size + 1) → MvPolynomial (Coord n) ℤ) :
    D.IsFormSystem d g ↔ ∃ G : ChartForms (ofObjects D), G.d = d ∧ G.g = g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«isFormSystem_iff_exists_chartForms» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isFormSystem_iff_exists_chartForms_c69d37166aca
