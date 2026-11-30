-- Prove2me | Theorems.hex_80.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:36.998637+00:00
-- url     : https://prove2.me/theorems/804a6c83-c9c2-5679-8942-39fc777e4748
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated is Multi Homog mul cbf4b44d761d: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated is Multi Homog mul cbf4b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated is Multi Homog mul cbf4b44d761d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated is Multi Homog mul cbf4b44d761d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L18-L23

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d {p q : MRingOver S ι} {a b : K → ℕ} (hp : IsMultiHomog p a)
    (hq : IsMultiHomog q b) : IsMultiHomog (p * q) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
