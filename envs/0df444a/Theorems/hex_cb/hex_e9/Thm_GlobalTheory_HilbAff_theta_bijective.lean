-- Prove2me | Theorems.hex_cb.hex_e9.Thm_GlobalTheory_HilbAff_theta_bijective
-- name    : GlobalTheory.HilbAff.theta_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:45.750137+00:00
-- url     : https://prove2.me/theorems/cbe928d5-9d21-4320-a113-b55ce7dfb837
-- title:
--   Hilb Aff: theta bijective
-- statement:
--   The Hilb Aff construction uses the theta bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionTensorPullbackRingHomBijective.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionTensorPullbackRingHomBijective.lean#L8-L43

import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.theta_bijective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}}
    (g : T ⟶ Spec (CommRingCat.of A)) (U : T.affineOpens) :
    Function.Bijective (theta A B g U) := by sorry
