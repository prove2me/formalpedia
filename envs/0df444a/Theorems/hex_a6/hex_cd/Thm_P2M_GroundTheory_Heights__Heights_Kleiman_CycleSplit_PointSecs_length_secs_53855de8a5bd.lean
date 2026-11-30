-- Prove2me | Theorems.hex_a6.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:04.36428+00:00
-- url     : https://prove2.me/theorems/a6cd91af-6234-573b-90cf-f2aae2ccb659
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs length secs 53855de8a5bd: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs length secs 53855de8a5bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs length secs 53855de8a5bd construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs length secs 53855de8a5bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L189-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L189-L201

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) (Q : LineBundle S y) (c : ℤ) :
    Module.length S (Q.twist (twistSys S y c)).secs = Module.length S (chartRing S y (singleChart hj)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«PointSecs».«length_secs» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd
