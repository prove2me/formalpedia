-- Prove2me | Theorems.hex_cb.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_local_bound_6578badcb3d0
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_local_bound_6578badcb3d0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:09.933525+00:00
-- url     : https://prove2.me/theorems/cbfce099-ac7d-56e7-9b3b-77a91733603f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S local bound 6578badcb3d0: P2 M Ground Theory Heights  Heights Effective HS Division Near S local bound 6578badcb3d0
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S local bound 6578badcb3d0 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S local bound 6578badcb3d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L84-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L84-L175

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_local_bound_6578badcb3d0 (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D)
    (T : ℕ) (hDT : D ≤ T) (F : Fin X.A.n → X.U → ℂ) (hF : F ∈ topSections X.A X.L₂ X.L (D + T))
    (hfil : IsFil X.A Z.s F (T - D)) (t : ℝ) (ht : 0 < t + 1) (x₀ : X.U)
    (hx₀ : x₀ ∈ zeroSet X.A Z.s) (c : Fin X.A.n) (hc : c = chartIdx X.A x₀) :
    ∃ ε > (0 : ℝ), ∃ K : ℝ, Metric.ball (X.A.chart c x₀) ε ⊆ (X.A.chart c).target ∧
      ∀ w ∈ Metric.ball (X.A.chart c x₀) ε,
        ENNReal.ofReal (2 ^ D * ‖F c ((X.A.chart c).symm w)‖ ^ 2 *
            (∑ i, ‖Z.s i c ((X.A.chart c).symm w)‖ ^ 2) ^ (-(t + 1)) *
            Real.exp (-(φA.φ c ((X.A.chart c).symm w) +
              ((T : ℝ) - 1 - t) * fsWeight X.e c ((X.A.chart c).symm w)))) ≤
          ENNReal.ofReal (K * ‖w - X.A.chart c x₀‖ ^ (2 * ((T : ℝ) - D) - 2 * (t + 1))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«local_bound» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_local_bound_6578badcb3d0
