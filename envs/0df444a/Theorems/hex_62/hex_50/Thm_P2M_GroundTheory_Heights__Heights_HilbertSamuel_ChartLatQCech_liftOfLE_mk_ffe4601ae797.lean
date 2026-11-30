-- Prove2me | Theorems.hex_62.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_liftOfLE_mk_ffe4601ae797
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_liftOfLE_mk_ffe4601ae797
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:32:39.677817+00:00
-- url     : https://prove2.me/theorems/6250df4c-9d8c-5835-bff5-4271a923ddb3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech lift Of LE mk ffe4601ae797: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech lift Of LE mk ffe4601ae797
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech lift Of LE mk ffe4601ae797 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech lift Of LE mk ffe4601ae797 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L172-L175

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_liftOfLE_mk_ffe4601ae797 {T T' : Submonoid (MRingOver ℚ ι)} (h : T ≤ T')
    (m : MRingOver ℚ ι ⧸ idealOver y ℚ) (s : T) :
    LocalizedModule.liftOfLE T T' h (LocalizedModule.mk m s) = LocalizedModule.mk m (⟨s.1, h s.2⟩ : T') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«liftOfLE_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_liftOfLE_mk_ffe4601ae797
