-- Prove2me | Theorems.hex_ad.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellMon_notMem_e5e40e0ee9a9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellMon_notMem_e5e40e0ee9a9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:21.401064+00:00
-- url     : https://prove2.me/theorems/ad842456-b0ec-5bf8-9788-f6bf180f34e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Mon not Mem e5e40e0ee9a9: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Mon not Mem e5e40e0ee9a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Mon not Mem e5e40e0ee9a9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen cell Mon not Mem e5e40e0ee9a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenAgree.lean#L104-L114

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellMon_notMem_e5e40e0ee9a9 {P : Ideal (MRingOver S ι)} (hP : P.IsPrime) {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨k, c k⟩ : MRingOver S ι) ∉ P) {v : MRingOver S ι}
    (hv : v ∈ KH.cellMon S (chart c).1) : v ∉ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«cellMon_notMem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_cellMon_notMem_e5e40e0ee9a9
