-- Prove2me | Theorems.hex_95.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:23.384275+00:00
-- url     : https://prove2.me/theorems/958bb971-583e-4fee-8638-e133f2b1f7ac
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord eq 5a5368258170: P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord eq 5a5368258170
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord eq 5a5368258170 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord eq 5a5368258170 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PUnipotentCoordinates.lean#L34-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PUnipotentCoordinates.lean#L34-L75

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170 {R : Type} [CommRing R] {N : ℕ} (a : LowerPairs N → R)
    (m l : Fin N) (h : l < m) :
    pluckerCoord (firstRows (unipotentMatrix a) (l.val + 1) l.isLt) (insert m (Finset.Iio l)) =
      a ⟨(m, l), h⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«unipotent_pluckerCoord_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170
