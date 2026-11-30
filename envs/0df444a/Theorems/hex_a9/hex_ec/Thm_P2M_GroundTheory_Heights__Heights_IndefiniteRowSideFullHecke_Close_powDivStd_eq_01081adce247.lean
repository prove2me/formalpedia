-- Prove2me | Theorems.hex_a9.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:11:17.639081+00:00
-- url     : https://prove2.me/theorems/a9eca028-dce5-41e6-81d6-9de9b5e18a2c
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close pow Div Std eq 01081adce247: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close pow Div Std eq 01081adce2
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close pow Div Std eq 01081adce247 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close pow Div Std eq 01081adce247 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/OneBlockIdealEqComapProjIdeal.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/OneBlockIdealEqComapProjIdeal.lean#L27-L36

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247 (M : HermLine n) (k : ℕ) :
    powDivStd M k = (M.pow k).mul (HermLine.standard n).inv := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«powDivStd_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247
