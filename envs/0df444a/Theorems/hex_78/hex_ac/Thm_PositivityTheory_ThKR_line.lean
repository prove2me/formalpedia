-- Prove2me | Theorems.hex_78.hex_ac.Thm_PositivityTheory_ThKR_line
-- name    : PositivityTheory.ThKR.line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:37.405963+00:00
-- url     : https://prove2.me/theorems/78ac5f30-d76d-5ff0-83c7-6ca8e671c570
-- title:
--   Th KR: line
-- statement:
--   The Th KR construction uses the line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L351-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L351-L377

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad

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
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
variable [DecidableEq l]

theorem PositivityTheory.ThKR.line (hL : LocalLift) {X : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hX : X ∈ LieAlgebra.Symplectic.sp l ℝ)
    (S : ℝ → Sch l →L[ℂ] Sch l) (hc : ∀ t, Conf (S t)) (S0 : S 0 = 1) (Sm : ∀ t u, S (t + u) = S t * S u)
    (Sc : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun t => T (S t f))
    (hS : ∀ (t : ℝ) (U : (Sch l →L[ℂ] Sch l)ˣ), Im (NormedSpace.exp (t • X)) U.1 → ∃ c : ℂ, S t = c • U.1) :
    ∃ z : ℂ, ∀ (T : Sch l →L[ℂ] ℂ) f, HasDerivAt (fun t => T (S t f)) (T (quad X f + z • f)) 0 := by sorry
