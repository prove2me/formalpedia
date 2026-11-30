-- Prove2me | Theorems.hex_aa.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_rowSum_eq_cbc43c8b59e6
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_rowSum_eq_cbc43c8b59e6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:51.092271+00:00
-- url     : https://prove2.me/theorems/aa66fd04-7cfc-500c-b6b4-4706f604ff41
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Leaves Orthogonal Sum row Sum eq cbc43c8b59e6: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Leaves Orthogonal S
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Leaves Orthogonal Sum row Sum eq cbc43c8b59e6 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Leaves Orthogonal Sum row Sum eq cbc43c8b59e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/FourierTailEqEisRest.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/FourierTailEqEisRest.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_f5.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_ExistsIntOfIsIntegralThree
import Definitions.hex_e0.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_FourierTailEqEisRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
open Complex

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_rowSum_eq_cbc43c8b59e6 (m : ℤ) (τ : UpperHalfPlane) (s : ℂ) :
    rowSum m τ s = GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.rowSum m τ s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LeavesOrthogonalSum».«rowSum_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_rowSum_eq_cbc43c8b59e6
