-- Prove2me | Theorems.hex_96.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_isSmoothHerm_constLine_db99d6ae875f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_isSmoothHerm_constLine_db99d6ae875f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:05.435324+00:00
-- url     : https://prove2.me/theorems/96a022a6-8683-5a2f-a77a-663d69e23f4b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 is Smooth Herm const Line db99d6ae875f: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 is Smooth Herm const Line db99d6ae875f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 is Smooth Herm const Line db99d6ae875f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 is Smooth Herm const Line db99d6ae875f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L59-L61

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_isSmoothHerm_constLine_db99d6ae875f (c : ℝ) : IsSmoothHerm (constLine (ι := ι) c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«isSmoothHerm_constLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_isSmoothHerm_constLine_db99d6ae875f
