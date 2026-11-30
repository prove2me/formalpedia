-- Prove2me | Theorems.hex_c8.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twist_idealSys_sub_mono_40ccbdb422bc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_twist_idealSys_sub_mono_40ccbdb422bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:02:04.128259+00:00
-- url     : https://prove2.me/theorems/c82e3afe-c1cf-4a6d-b59b-7cf8169deed2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman twist ideal Sys sub mono 40ccbdb422bc: P2 M Ground Theory Heights  Heights Kleiman twist ideal Sys sub mono 40ccbdb422bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman twist ideal Sys sub mono 40ccbdb422bc construction uses the P2 M Ground Theory Heights  Heights Kleiman twist ideal Sys sub mono 40ccbdb422bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSnapperHyperplane.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSnapperHyperplane.lean#L60-L63

import Mathlib
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_a9.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperHyperplaneSt
import Definitions.hex_e6.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperHyperplaneMidSt
import Definitions.hex_ee.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperQuotAddSt
import Definitions.hex_a4.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperQuotDevissageSt
import Definitions.hex_28.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplane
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
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_twist_idealSys_sub_mono_40ccbdb422bc (Q : SubSystem S x Ω) {J J' : Ideal (Poly S N)} (h : J ≤ J') (I : Chart x) :
    (Q.twist (idealSys x J)).sub I ≤ (Q.twist (idealSys x J')).sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«twist_idealSys_sub_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_twist_idealSys_sub_mono_40ccbdb422bc
