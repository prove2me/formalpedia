-- Prove2me | Theorems.hex_7f.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_frontCell_sub_29d18814410a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_frontCell_sub_29d18814410a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:22.348677+00:00
-- url     : https://prove2.me/theorems/7f128c16-a1c3-5b1c-b875-71b285d18cdc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex front Cell sub 29d18814410a: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex front Cell sub 29d18814410a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex front Cell sub 29d18814410a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex front Cell sub 29d18814410a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L26-L27

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_frontCell_sub_29d18814410a {n : ℕ} (C : KH.Cell K ι n) (l : K) : (frontCell C).1 l ⊆ C.1 l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«frontCell_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_frontCell_sub_29d18814410a
