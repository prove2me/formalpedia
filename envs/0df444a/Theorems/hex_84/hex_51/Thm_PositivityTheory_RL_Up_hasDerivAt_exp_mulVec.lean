-- Prove2me | Theorems.hex_84.hex_51.Thm_PositivityTheory_RL_Up_hasDerivAt_exp_mulVec
-- name    : PositivityTheory.RL.Up.hasDerivAt_exp_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:27.555025+00:00
-- url     : https://prove2.me/theorems/8451378b-055e-520a-98fc-4cc5fa650895
-- title:
--   Up: has Deriv At exp mul Vec
-- statement:
--   The Up construction uses the has Deriv At exp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieB.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieB.lean#L167-L176

import Mathlib
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_41.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
open GlobalTheory.RealWeil
variable {l : Type} [Fintype l]
variable [DecidableEq l]
attribute [instance] Meta.grp Meta.top
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem PositivityTheory.RL.Up.hasDerivAt_exp_mulVec {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) (w : n → ℝ) (a : n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ w) a) ((X *ᵥ w) a) 0 := by sorry
