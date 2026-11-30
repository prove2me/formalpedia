-- Prove2me | Theorems.hex_85.hex_75.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:12.077372+00:00
-- url     : https://prove2.me/theorems/85758564-13fb-52da-9f84-a56c841e1acc
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place is Unit of is Unit curve To Point c89ccab9d608: P2 M Ground Theory Heights  Heights Normal Model Place is Unit of is Unit curve To Point c89ccab9
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place is Unit of is Unit curve To Point c89ccab9d608 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place is Unit of is Unit curve To Point c89ccab9d608 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L135-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L135-L152

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608 (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal)
    (x : curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)) (hx : IsUnit (curveToPoint M w x)) : IsUnit x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«isUnit_of_isUnit_curveToPoint» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608
