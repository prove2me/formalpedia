-- Prove2me | Theorems.hex_89.hex_58.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_eq_d68885a90635
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_eq_d68885a90635
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:59.585215+00:00
-- url     : https://prove2.me/theorems/895869a9-bcc7-40b9-8f89-c3d774c90c05
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den eq d68885a90635: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den eq d68885a90635
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den eq d68885a90635 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den eq d68885a90635 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L160-L161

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
variable {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_eq_d68885a90635 (G : ChartForms D) (Γ : GenSystem P) :
    den G Γ = (toObjects D).den G.d G.g Γ.f Γ.δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«den_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_eq_d68885a90635
