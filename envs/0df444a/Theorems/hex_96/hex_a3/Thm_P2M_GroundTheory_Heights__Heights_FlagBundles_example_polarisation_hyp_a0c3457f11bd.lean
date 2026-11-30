-- Prove2me | Theorems.hex_96.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_example_polarisation_hyp_a0c3457f11bd
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_example_polarisation_hyp_a0c3457f11bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:24.824048+00:00
-- url     : https://prove2.me/theorems/96a3a6a1-80f3-4a94-be70-fc59fc5d1acb
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles example polarisation hyp a0c3457f11bd: P2 M Ground Theory Heights  Heights Flag Bundles example polarisation hyp a0c3457f11bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles example polarisation hyp a0c3457f11bd construction uses the P2 M Ground Theory Heights  Heights Flag Bundles example polarisation hyp a0c3457f11bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L414-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L414-L416

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_example_polarisation_hyp_a0c3457f11bd :
    ∀ c : Fin 2 → ℚ, MvPolynomial.lcoeff ℚ (Finsupp.single 0 2) ((∑ i, C (c i) * X i) ^ 2) =
      MvPolynomial.lcoeff ℚ (Finsupp.single 0 2) ((∑ i, C (c i) * X i) ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«example_polarisation_hyp» := P2M_GroundTheory_Heights__Heights_FlagBundles_example_polarisation_hyp_a0c3457f11bd
