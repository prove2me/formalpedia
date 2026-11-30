-- Prove2me | Theorems.hex_b2.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_fracQ_80fb68f133b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_fracQ_80fb68f133b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:19.106243+00:00
-- url     : https://prove2.me/theorems/b24a406b-cfbe-56a0-b702-78f4cca26f84
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists frac Q 80fb68f133b6: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists frac Q 80fb68f133b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists frac Q 80fb68f133b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech exists frac Q 80fb68f133b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L272-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L272-L290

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_fracQ_80fb68f133b6 (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Ω} (b : K → ℤ)
    (hs : s * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ chartRingQ y c) :
    ∃ (e d : K → ℕ) (F : MRingOver ℚ ι), IsMultiHomog F d ∧ (∀ k, (d k : ℤ) = e k + b k) ∧
      aeval y F = s * ∏ k, y ⟨k, c k⟩ ^ e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«exists_fracQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_exists_fracQ_80fb68f133b6
