-- Prove2me | Theorems.hex_7c.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:54:11.212042+00:00
-- url     : https://prove2.me/theorems/7cb41429-4f4d-4c61-98c0-7045f2cc9011
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv ext Ideal d0d09329c31f: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close A
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv ext Ideal d0d09329c31f construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv ext Ideal d0d09329c31f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/AddBlockEquivSymmChartRingMap.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/AddBlockEquivSymmChartRingMap.lean#L84-L93

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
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
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal mConeMap)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
variable {P : ArithVariety n} (D : GroundTheory.Heights₂.Heights.AddBlockData P)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f : (toIndefiniteRowSideFullHecke D).ext = D.extIdeal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«AddBlockEq».«addBlockEquiv_extIdeal» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f
