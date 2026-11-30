-- Prove2me | Theorems.hex_59.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_segre_lift_cf3a885e17ee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_segre_lift_cf3a885e17ee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:56:11.494901+00:00
-- url     : https://prove2.me/theorems/597a1bda-842f-4a4b-affa-d5c0af7459d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At segre lift cf3a885e17ee: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At segre lift cf3a885e17
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At segre lift cf3a885e17ee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge analytic At segre lift cf3a885e17ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeAnalytic.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeAnalytic.lean#L32-L41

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_segre_lift_cf3a885e17ee (x : R.X) (j : Fin R.A.n) {u : Fin e → ℂ}
    (hu : u ∈ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x) :
    AnalyticAt ℂ (fun v => Ψ (segre (R.lift x ((R.A.chart j).symm v)))) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«analyticAt_segre_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_analyticAt_segre_lift_cf3a885e17ee
