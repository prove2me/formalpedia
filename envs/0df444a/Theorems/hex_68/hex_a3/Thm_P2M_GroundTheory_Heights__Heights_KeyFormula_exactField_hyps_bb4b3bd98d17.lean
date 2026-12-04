-- Prove2me | Theorems.hex_68.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_exactField_hyps_bb4b3bd98d17
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_exactField_hyps_bb4b3bd98d17
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:08.374074+00:00
-- url     : https://prove2.me/theorems/68a32868-15e3-550d-9e15-162640fa30d5
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula exact Field hyps bb4b3bd98d17: P2 M Ground Theory Heights  Heights Key Formula exact Field hyps bb4b3bd98d17
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula exact Field hyps bb4b3bd98d17 construction uses the P2 M Ground Theory Heights  Heights Key Formula exact Field hyps bb4b3bd98d17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ThetaKeyFormula/RigSymFormTauIIsBasisOf.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ThetaKeyFormula/RigSymFormTauIIsBasisOf.lean#L30-L52

import Mathlib
import Definitions.hex_67.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ZeroSetFinite
import Definitions.hex_a3.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ThetaThreeFamLinearIndependent
import Definitions.hex_5e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauIIsBasisOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_exactField_hyps_bb4b3bd98d17 :
    rigSymFormTauI.g = 1 ∧ 3 ≤ 3 ∧ 1 ≤ 1 ∧ rigSymFormTauI.IsBasisOf 3 (r := 2) thetaThreeFam ∧
      (∀ i : Fin rigSymFormTauI.g,
        ((fun _ => MvPolynomial.X 0 : Fin rigSymFormTauI.g → MvPolynomial (Fin (2 + 1)) ℂ) i).IsHomogeneous 1) ∧
      rigSymFormTauI.ZeroSetFinite
        (fun i => rigSymFormTauI.formSec (r := 2) thetaThreeFam
          ((fun _ => MvPolynomial.X 0 : Fin rigSymFormTauI.g → MvPolynomial (Fin (2 + 1)) ℂ) i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«exactField_hyps» := P2M_GroundTheory_Heights__Heights_KeyFormula_exactField_hyps_bb4b3bd98d17
