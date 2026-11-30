-- Prove2me | Theorems.hex_69.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_quot_retract_8a56b0c91473
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_quot_retract_8a56b0c91473
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:46.596688+00:00
-- url     : https://prove2.me/theorems/6991b77b-e414-5b8e-bab9-1f8b3215df0d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman quot retract 8a56b0c91473: P2 M Ground Theory Heights  Heights Kleiman quot retract 8a56b0c91473
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman quot retract 8a56b0c91473 construction uses the P2 M Ground Theory Heights  Heights Kleiman quot retract 8a56b0c91473 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L13-L22

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_quot_retract_8a56b0c91473 {R R' X Y : Type*} [Ring R] [Ring R'] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R' Y] (P : Submodule R X) (Q : Submodule R' Y) (f : X →+ Y) (g : Y →+ X)
    (hf : ∀ x ∈ P, f x ∈ Q) (hg : ∀ y ∈ Q, g y ∈ P) (hgf : ∀ x, g (f x) = x) :
    ∃ (ι : X ⧸ P →+ Y ⧸ Q) (π : Y ⧸ Q →+ X ⧸ P), ∀ z, π (ι z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«quot_retract» := P2M_GroundTheory_Heights__Heights_Kleiman_quot_retract_8a56b0c91473
