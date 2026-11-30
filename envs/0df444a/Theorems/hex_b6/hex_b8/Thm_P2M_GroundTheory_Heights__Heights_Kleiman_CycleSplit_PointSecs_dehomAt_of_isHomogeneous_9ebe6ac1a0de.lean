-- Prove2me | Theorems.hex_b6.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:37.369034+00:00
-- url     : https://prove2.me/theorems/b6b88da2-cae5-51cc-851d-5100a53a6d6d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs dehom At of is Homogeneous 9ebe6ac1a0de: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs dehom At of is Homogeneou
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs dehom At of is Homogeneous 9ebe6ac1a0de construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Point Secs dehom At of is Homogeneous 9ebe6ac1a0de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean#L23-L27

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de (j : Fin (N + 1)) {f : Poly S N} {e : ℕ} (hf : f.IsHomogeneous e) :
    dehomAt S y j f = aeval y f / y j ^ e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«PointSecs».«dehomAt_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de
