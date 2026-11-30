-- Prove2me | Theorems.hex_51.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:12.377461+00:00
-- url     : https://prove2.me/theorems/51be4e84-1ae7-5fa5-9328-14618c48c7ee
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place le ker first Coords d5df89b39617: P2 M Ground Theory Heights  Heights Normal Model Place le ker first Coords d5df89b39617
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place le ker first Coords d5df89b39617 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place le ker first Coords d5df89b39617 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L53-L57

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

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617 (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    J ≤ RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«le_ker_firstCoords» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617
