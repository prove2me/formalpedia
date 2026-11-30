-- Prove2me | Theorems.hex_cc.hex_05.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_equiv_ee8741674ec6
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_equiv_ee8741674ec6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:47.719519+00:00
-- url     : https://prove2.me/theorems/cc055ed8-a4c9-577f-8810-bace3718ec2f
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Ring Description equiv ee8741674ec6: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Ring Description equiv ee8741674ec6 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Ring Description equiv ee8741674ec6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ChartRingDescriptionAltHolds.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ChartRingDescriptionAltHolds.lean#L98-L101

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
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
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_equiv_ee8741674ec6 :
    GroundTheory.Heights₂.Heights.ChartRingDescription.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartRingDescription.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«ChartRingDescription».«equiv» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_equiv_ee8741674ec6
