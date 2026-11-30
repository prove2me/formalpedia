-- Prove2me | Theorems.hex_b2.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_aeval_eq_eval_mConeMap_c88ac305c005
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_aeval_eq_eval_mConeMap_c88ac305c005
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:01.423248+00:00
-- url     : https://prove2.me/theorems/b2431244-5df1-5f87-90d4-4364c796d7ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height aeval eq eval m Cone Map c88ac305c005: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height aeval
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height aeval eq eval m Cone Map c88ac305c005 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height aeval eq eval m Cone Map c88ac305c005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionPointHeight.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionPointHeight.lean#L23-L30

import Mathlib
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionPointHeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_aeval_eq_eval_mConeMap_c88ac305c005 (y : (Σ k, ι k) → Ω) (f : MRing ι) :
    aeval y f = eval (fun _ ↦ (1 : Ω)) (mConeMap y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionPointHeight».«aeval_eq_eval_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_aeval_eq_eval_mConeMap_c88ac305c005
