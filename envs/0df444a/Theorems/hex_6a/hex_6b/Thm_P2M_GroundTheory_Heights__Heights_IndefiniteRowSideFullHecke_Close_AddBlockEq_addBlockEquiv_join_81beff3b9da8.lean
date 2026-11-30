-- Prove2me | Theorems.hex_6a.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_join_81beff3b9da8
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_join_81beff3b9da8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:02.548379+00:00
-- url     : https://prove2.me/theorems/6a6b4dd1-9b36-5a46-9fad-8c7bc57aa85a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv join 81beff3b9da8: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Bl
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv join 81beff3b9da8 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Add Block Eq add Block Equiv join 81beff3b9da8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/AddBlockEquivSymmChartRingMap.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/AddBlockEquivSymmChartRingMap.lean#L99-L102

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_join_81beff3b9da8 {F : Type*} (z : Cone n F) (z' : Fin (D.size + 1) → F) :
    (toIndefiniteRowSideFullHecke D).join z z' = D.joinPt z z' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«AddBlockEq».«addBlockEquiv_join» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_join_81beff3b9da8
