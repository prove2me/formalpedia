-- Prove2me | Theorems.hex_70.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:20.399874+00:00
-- url     : https://prove2.me/theorems/709c0a07-b530-5f98-8550-54137d80c04d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists rep e3cdedb553fc: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists rep e3cdedb553fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists rep e3cdedb553fc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists rep e3cdedb553fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L292-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L292-L313

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hcT : ∀ e, cmq c e ∈ T) {s : Ω} {b : K → ℤ}
    (hs : s * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ chartRingQ y c) :
    ∃ x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b, val y T x = s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«exists_rep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_rep_e3cdedb553fc
