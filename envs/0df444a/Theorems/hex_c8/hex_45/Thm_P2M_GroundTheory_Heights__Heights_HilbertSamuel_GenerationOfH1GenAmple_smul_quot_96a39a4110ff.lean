-- Prove2me | Theorems.hex_c8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:07.551586+00:00
-- url     : https://prove2.me/theorems/c8452c03-556b-5175-8d5c-0d15d0dede3a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample smul quot 96a39a4110ff: P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample smul quot 96a39a4110
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample smul quot 96a39a4110ff construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample smul quot 96a39a4110ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L44-L46

import Mathlib
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_ae.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedVOfGeneratedMod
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenerationOfH1GenAmple
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff (f : MRingOver S ι) (m : MRingOver S ι ⧸ V) : f • m = Ideal.Quotient.mk V f * m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenerationOfH1GenAmple».«smul_quot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff
