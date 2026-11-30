-- Prove2me | Theorems.hex_4a.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_sum_b63e9ef24f82
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_sum_b63e9ef24f82
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:44:21.546297+00:00
-- url     : https://prove2.me/theorems/4a4df576-8315-43c0-854d-30b1038f09d6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman UT to L sum b63e9ef24f82: P2 M Ground Theory Heights  Heights Kleiman UT to L sum b63e9ef24f82
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman UT to L sum b63e9ef24f82 construction uses the P2 M Ground Theory Heights  Heights Kleiman UT to L sum b63e9ef24f82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L29-L30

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_sum_b63e9ef24f82 {η : Fin (r + 1) → Ω} {ι : Type*} (s : Finset ι) (f : ι → UT x η) :
    UT.toL (∑ j ∈ s, f j) = ∑ j ∈ s, UT.toL (f j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«UT».«toL_sum» := P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_sum_b63e9ef24f82
