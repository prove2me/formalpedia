-- Prove2me | Theorems.hex_6d.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:40.043367+00:00
-- url     : https://prove2.me/theorems/6d03412a-c3e5-5cd4-95c6-9070168afa64
-- title:
--   P2 M Ground Theory Heights  Heights Inter BCMult Proof flat map ead5ae7ab6b8: P2 M Ground Theory Heights  Heights Inter BCMult Proof flat map ead5ae7ab6b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter BCMult Proof flat map ead5ae7ab6b8 construction uses the P2 M Ground Theory Heights  Heights Inter BCMult Proof flat map ead5ae7ab6b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBCMult.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBCMult.lean#L36-L37

import Mathlib
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_bc.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PReducedCutLength
import Definitions.hex_24.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBCMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial IsLocalRing
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BCMultProof
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8 : (MvPolynomial.map (algebraMap ℚ ℂ) : MRing ι ℚ →+* MRing ι ℂ).Flat := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BCMultProof».«flat_map» := P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8
