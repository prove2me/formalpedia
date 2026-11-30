-- Prove2me | Theorems.hex_9f.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_quotPart_mul_0d74d13f87cd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_quotPart_mul_0d74d13f87cd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:15:55.087512+00:00
-- url     : https://prove2.me/theorems/9f18de8d-2c91-43d5-a88d-4b1a6b3a5105
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated quot Part mul 0d74d13f87cd: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated quot Part mul 0d74d13f87cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated quot Part mul 0d74d13f87cd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated quot Part mul 0d74d13f87cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L38-L50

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_quotPart_mul_0d74d13f87cd {c d : K → ℤ} {x y : MRingOver S ι ⧸ V} (hx : x ∈ KH.quotPart S V c)
    (hy : y ∈ KH.quotPart S V d) : x * y ∈ KH.quotPart S V (c + d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«quotPart_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_quotPart_mul_0d74d13f87cd
