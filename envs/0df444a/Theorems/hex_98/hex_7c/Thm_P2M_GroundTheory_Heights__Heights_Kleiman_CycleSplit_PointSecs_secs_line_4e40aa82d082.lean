-- Prove2me | Theorems.hex_98.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:10.983685+00:00
-- url     : https://prove2.me/theorems/987cd0d2-4eb6-56db-85a6-1cfa88dd9951
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs secs line 4e40aa82d082: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs secs line 4e40aa82d082
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs secs line 4e40aa82d082 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs secs line 4e40aa82d082 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L161-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L161-L187

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082 (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) (Q : LineBundle S y) (c : ℤ) :
    ∃ f : K, f ≠ 0 ∧ ∀ z, z ∈ (Q.twist (twistSys S y c)).secs ↔
      ∃ a ∈ chartRing S y (singleChart hj), z = a * f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«PointSecs».«secs_line» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_secs_line_4e40aa82d082
