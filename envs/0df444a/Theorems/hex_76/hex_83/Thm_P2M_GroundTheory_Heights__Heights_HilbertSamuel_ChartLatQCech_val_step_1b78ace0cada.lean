-- Prove2me | Theorems.hex_76.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_1b78ace0cada
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_1b78ace0cada
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:24.567383+00:00
-- url     : https://prove2.me/theorems/76835e54-790d-5c53-9402-fdd5a4d4b60e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step 1b78ace0cada: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step 1b78ace0cada
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step 1b78ace0cada construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step 1b78ace0cada property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L506-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L506-L517

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_0b.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_step_ebe59d7121bf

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
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
variable {v : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ idealOver y ℚ) 0}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_1b78ace0cada (hz : KH.cechD ℚ ι _ 0 v = 0) {c d : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) (k0 : K) (hcd : ∀ k ≠ k0, c k = d k) :
    val y _ (v (chartCell c)) = val y _ (v (chartCell d)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«val_step» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_1b78ace0cada
