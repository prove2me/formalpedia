-- Prove2me | Theorems.hex_c5.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_generated_add_6563584930bf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_generated_add_6563584930bf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:15:33.489113+00:00
-- url     : https://prove2.me/theorems/c51fc13c-3db5-4473-a155-c71d19f9fb7b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated generated add 6563584930bf: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated generated add 6563584930bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated generated add 6563584930bf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated generated add 6563584930bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L236-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L236-L258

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_generated_add_6563584930bf {a b : K → ℤ} (ha : KH.GeneratedV S V a) (hb : KH.GeneratedV S V b) :
    KH.GeneratedV S V (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«generated_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_generated_add_6563584930bf
