-- Prove2me | Theorems.hex_bf.hex_91.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_sectionTyping_holds_d8a296ff9f05
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_sectionTyping_holds_d8a296ff9f05
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:14.173269+00:00
-- url     : https://prove2.me/theorems/bf914da6-56bb-5762-bb0d-34005946e861
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map section Typing holds d8a296ff9f05: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomi
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map section Typing holds d8a296ff9f05 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Monomial Map section Typing holds d8a296ff9f05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/IsWeightedHomogeneousMonomialOf.lean#L42-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/IsWeightedHomogeneousMonomialOf.lean#L42-L117

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_sectionTyping_holds_d8a296ff9f05 : GroundTheory.Heights₂.Heights.MonomialMap.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«MonomialMap».«sectionTyping_holds» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_sectionTyping_holds_d8a296ff9f05
