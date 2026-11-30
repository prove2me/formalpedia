-- Prove2me | Theorems.hex_9a.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_chartMon_homog_c00fbf7e4cd5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_chartMon_homog_c00fbf7e4cd5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:58.947171+00:00
-- url     : https://prove2.me/theorems/9a450f23-19ee-59c6-97da-738b37eed969
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample chart Mon homog c00fbf7e4cd5: P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample chart Mon homo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample chart Mon homog c00fbf7e4cd5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generation Of H1 Gen Ample chart Mon homog c00fbf7e4cd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/GeneratedVOfGeneratedMod.lean#L26-L27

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_chartMon_homog_c00fbf7e4cd5 (c : ∀ k, ι k) (n : K → ℕ) : IsMultiHomog (chartMon (S := S) c n) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenerationOfH1GenAmple».«chartMon_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_chartMon_homog_c00fbf7e4cd5
