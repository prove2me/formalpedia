-- Prove2me | Theorems.hex_97.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_of_val_eq_4b57803337b0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_of_val_eq_4b57803337b0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:42.705495+00:00
-- url     : https://prove2.me/theorems/977600a8-2ef6-5dff-b928-c8cd51431187
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq of val eq 4b57803337b0: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq of val eq 4b57803337b0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq of val eq 4b57803337b0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq of val eq 4b57803337b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L206-L213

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_of_val_eq_4b57803337b0 {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) {b : K → ℤ}
    {x x' : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b)
    (hx' : x' ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b) (h : val y T x = val y T x') : x = x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«eq_of_val_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_of_val_eq_4b57803337b0
