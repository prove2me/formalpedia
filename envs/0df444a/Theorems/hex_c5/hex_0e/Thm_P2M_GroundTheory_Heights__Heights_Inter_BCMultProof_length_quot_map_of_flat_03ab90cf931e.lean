-- Prove2me | Theorems.hex_c5.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_length_quot_map_of_flat_03ab90cf931e
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_length_quot_map_of_flat_03ab90cf931e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:42:58.030291+00:00
-- url     : https://prove2.me/theorems/c50e00a2-7c05-4b34-93c1-9e80860894db
-- title:
--   P2 M Ground Theory Heights  Heights Inter BCMult Proof length quot map of flat 03ab90cf931e: P2 M Ground Theory Heights  Heights Inter BCMult Proof length quot map of flat 03ab90cf931e
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter BCMult Proof length quot map of flat 03ab90cf931e construction uses the P2 M Ground Theory Heights  Heights Inter BCMult Proof length quot map of flat 03ab90cf931e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBCMult.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBCMult.lean#L16-L30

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

theorem P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_length_quot_map_of_flat_03ab90cf931e {A L : Type*} [CommRing A] [IsLocalRing A] [CommRing L]
    [IsLocalRing L] (φ : A →+* L) [IsLocalHom φ] (hflat : φ.Flat)
    (hmax : (maximalIdeal A).map φ = maximalIdeal L) (J : Ideal A) :
    Module.length L (L ⧸ J.map φ) = Module.length A (A ⧸ J) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BCMultProof».«length_quot_map_of_flat» := P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_length_quot_map_of_flat_03ab90cf931e
