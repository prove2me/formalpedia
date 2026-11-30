-- Prove2me | Theorems.hex_9a.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_potOf_a95ebcf8b18b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_potOf_a95ebcf8b18b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:45.729986+00:00
-- url     : https://prove2.me/theorems/9a8c0a3a-3cdb-464a-8568-03ac13e608ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On pot Of a95ebcf8b18b: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On pot Of a95ebcf8b18b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On pot Of a95ebcf8b18b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On pot Of a95ebcf8b18b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L27-L35

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Theorems.hex_cc.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_Geo_contDiffOn_potOf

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial ReciprocityTheory.AnForm.M Filter Topology MeasureTheory
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_potOf_a95ebcf8b18b (R : AnRes P J e) {L : HermLine ι} (hL : IsSmoothHerm L) (x : R.X)
    (j : Fin R.A.n) :
    ContDiffOn ℝ ∞ (fun y => Real.log (L.h (R.lift x ((R.A.chart j).symm y))))
      ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«contDiffOn_potOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_potOf_a95ebcf8b18b
