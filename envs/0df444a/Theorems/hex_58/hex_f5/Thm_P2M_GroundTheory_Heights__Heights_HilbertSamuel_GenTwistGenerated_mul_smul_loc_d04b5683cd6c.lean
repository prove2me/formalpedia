-- Prove2me | Theorems.hex_58.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mul_smul_loc_d04b5683cd6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mul_smul_loc_d04b5683cd6c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:24.319969+00:00
-- url     : https://prove2.me/theorems/58f56359-7c73-418f-8176-75050c2fde28
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mul smul loc d04b5683cd6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mul smul loc d04b5683cd6c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mul smul loc d04b5683cd6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated mul smul loc d04b5683cd6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L67-L74

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mul_smul_loc_d04b5683cd6c {T : Submonoid (MRingOver S ι)} (s : S)
    (x y : LocalizedModule T (MRingOver S ι ⧸ V)) : x * (s • y) = s • (x * y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«mul_smul_loc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mul_smul_loc_d04b5683cd6c
