-- Prove2me | Theorems.hex_a5.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KThm_generated_twistSys_one_94b99c7842cc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KThm_generated_twistSys_one_94b99c7842cc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T07:57:10.863702+00:00
-- url     : https://prove2.me/theorems/a596ddad-23b2-5fef-a07d-c30670a3c04e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KThm generated twist Sys one 94b99c7842cc: P2 M Ground Theory Heights  Heights Kleiman KThm generated twist Sys one 94b99c7842cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KThm generated twist Sys one 94b99c7842cc construction uses the P2 M Ground Theory Heights  Heights Kleiman KThm generated twist Sys one 94b99c7842cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleNefPlusAmple.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleNefPlusAmple.lean#L95-L99

import Mathlib
import Definitions.hex_fa.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GeneratedTwistSysZero
import Definitions.hex_5a.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleNefPlusAmple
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
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KThm_generated_twistSys_one_94b99c7842cc : (twistSys S x 1).Generated := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KThm».«generated_twistSys_one» := P2M_GroundTheory_Heights__Heights_Kleiman_KThm_generated_twistSys_one_94b99c7842cc
