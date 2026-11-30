-- Prove2me | Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:43:23.96952+00:00
-- url     : https://prove2.me/theorems/78af386b-968c-5db4-990f-ed66ae81f713
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman UT to L zsmul f0ddf9d4be5d: P2 M Ground Theory Heights  Heights Kleiman UT to L zsmul f0ddf9d4be5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman UT to L zsmul f0ddf9d4be5d construction uses the P2 M Ground Theory Heights  Heights Kleiman UT to L zsmul f0ddf9d4be5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L32-L32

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
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d {η : Fin (r + 1) → Ω} (k : ℤ) (v : UT x η) : UT.toL (k • v) = k • UT.toL v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«UT».«toL_zsmul» := P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d
