-- Prove2me | Theorems.hex_b7.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:32:40.602567+00:00
-- url     : https://prove2.me/theorems/b7da44c6-a3c4-5c0c-9c1a-843f90e1bdf8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq zero of val 75d155bdabb7: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq zero of val 75d155bdabb7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq zero of val 75d155bdabb7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech eq zero of val 75d155bdabb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L193-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L193-L204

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7 {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) {b : K → ℤ}
    {x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b) (h0 : val y T x = 0) : x = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«eq_zero_of_val» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_eq_zero_of_val_75d155bdabb7
