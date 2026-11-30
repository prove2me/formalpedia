-- Prove2me | Theorems.hex_73.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGen_generated_nonneg_09be8f80b591
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGen_generated_nonneg_09be8f80b591
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:17.687073+00:00
-- url     : https://prove2.me/theorems/7399fc36-972e-5f55-a7d1-1a56fab96219
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Gen generated nonneg 09be8f80b591: P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Gen generated nonneg 09be8f80b591
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Gen generated nonneg 09be8f80b591 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Gen generated nonneg 09be8f80b591 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSerreGen.lean#L22-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSerreGen.lean#L22-L66

import Mathlib
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_5c.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGen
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SerreGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGen_generated_nonneg_09be8f80b591 (d : K → ℕ) : KH.GeneratedV S V (fun k => (d k : ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SerreGen».«generated_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGen_generated_nonneg_09be8f80b591
