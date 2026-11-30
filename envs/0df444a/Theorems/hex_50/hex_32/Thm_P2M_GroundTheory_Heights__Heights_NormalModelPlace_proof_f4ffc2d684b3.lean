-- Prove2me | Theorems.hex_50.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_proof_f4ffc2d684b3
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_proof_f4ffc2d684b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:58.831052+00:00
-- url     : https://prove2.me/theorems/5032b3b0-6b32-5f15-bc9d-5db3cc52dd71
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place proof f4ffc2d684b3: P2 M Ground Theory Heights  Heights Normal Model Place proof f4ffc2d684b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place proof f4ffc2d684b3 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place proof f4ffc2d684b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L193-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L193-L323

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
set_option hygiene false in
local notation "𝒜" => MvPolynomial (Fin n) ℂ
set_option hygiene false in
local notation "ℬ" => MvPolynomial (Fin n ⊕ Fin M.m) ℂ
set_option hygiene false in
local notation "𝒪" => curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒪̄" => curveNormalisation J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒯" => pointLocalRing M.ideal w
set_option hygiene false in
local notation "𝒦" => FractionRing (curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w))
set_option hygiene false in
local notation "ℱ" => FractionRing (pointLocalRing M.ideal w)
set_option hygiene false in
local notation "𝔏" => Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_proof_f4ffc2d684b3 : NormalModelPlace.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«proof» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_proof_f4ffc2d684b3
