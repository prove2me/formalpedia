-- Prove2me | Theorems.hex_aa.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_lift_chart_42e61f520cb5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_lift_chart_42e61f520cb5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:54:52.387954+00:00
-- url     : https://prove2.me/theorems/aa5e415a-d7d3-590b-904a-85f1807b2f22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At lift chart 42e61f520cb5: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At lift chart 42e61f520c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At lift chart 42e61f520cb5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At lift chart 42e61f520cb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeAnalytic.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeAnalytic.lean#L19-L22

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_4e.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeD
import Definitions.hex_7f.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeProj
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
  (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_lift_chart_42e61f520cb5 (x : R.X) (j : Fin R.A.n) {u : Fin e → ℂ}
    (hu : u ∈ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x) :
    AnalyticAt ℂ (fun v => R.lift x ((R.A.chart j).symm v)) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«analyticAt_lift_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_lift_chart_42e61f520cb5
