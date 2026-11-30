-- Prove2me | Theorems.hex_da.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_fderiv_fderiv_eq_of_add_const_910845f54f3a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_fderiv_fderiv_eq_of_add_const_910845f54f3a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:33:06.293133+00:00
-- url     : https://prove2.me/theorems/da9a1390-df14-5f58-bc98-d057c4f16c33
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 fderiv fderiv eq of add const 910845f54f3a: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 fderiv fderiv eq of add const 910845f54f3a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 fderiv fderiv eq of add const 910845f54f3a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 fderiv fderiv eq of add const 910845f54f3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L18-L23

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_fderiv_fderiv_eq_of_add_const_910845f54f3a {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {y : E}
    (b : ℝ) (h : ∀ᶠ y' in 𝓝 y, f y' = g y' + b) : fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«fderiv_fderiv_eq_of_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_fderiv_fderiv_eq_of_add_const_910845f54f3a
