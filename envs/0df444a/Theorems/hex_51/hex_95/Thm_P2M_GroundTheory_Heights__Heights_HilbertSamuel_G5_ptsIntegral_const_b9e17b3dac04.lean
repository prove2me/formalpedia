-- Prove2me | Theorems.hex_51.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_const_b9e17b3dac04
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_const_b9e17b3dac04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:05.488441+00:00
-- url     : https://prove2.me/theorems/51956a58-6b4f-50f1-96c4-9446296eef7f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral const b9e17b3dac04: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral const b9e17b3dac04
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral const b9e17b3dac04 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral const b9e17b3dac04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L45-L57

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_const_b9e17b3dac04 {e : ℕ} (P : Ideal (MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (c : ℝ) :
    ptsIntegral P φ (fun _ => c) = c * ptsIntegral P φ (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«ptsIntegral_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_const_b9e17b3dac04
