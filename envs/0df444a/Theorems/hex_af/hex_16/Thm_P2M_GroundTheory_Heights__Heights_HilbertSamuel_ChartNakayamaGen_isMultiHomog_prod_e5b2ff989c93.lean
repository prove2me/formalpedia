-- Prove2me | Theorems.hex_af.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:19.810042+00:00
-- url     : https://prove2.me/theorems/af16360e-de6c-54ed-9cfc-1eb454cf638a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen is Multi Homog prod e5b2ff989c93: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen is Multi Homog prod e5b2ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen is Multi Homog prod e5b2ff989c93 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen is Multi Homog prod e5b2ff989c93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L60-L70

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93 {β : Type} (s : Finset β) (f : β → MRingOver S ι) (a : β → K → ℕ)
    (h : ∀ i ∈ s, IsMultiHomog (f i) (a i)) : IsMultiHomog (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«isMultiHomog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93
