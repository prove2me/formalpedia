-- Prove2me | Theorems.hex_75.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245
-- name    : P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:02.278675+00:00
-- url     : https://prove2.me/theorems/75b9210a-d4aa-452c-b2a9-9819ced36a9d
-- title:
--   P2 M Ground Theory Heights  Heights exists roots Of Unity eval ne zero 46ef9d823245: P2 M Ground Theory Heights  Heights exists roots Of Unity eval ne zero 46ef9d823245
-- statement:
--   The P2 M Ground Theory Heights  Heights exists roots Of Unity eval ne zero 46ef9d823245 construction uses the P2 M Ground Theory Heights  Heights exists roots Of Unity eval ne zero 46ef9d823245 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseLift.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseLift.lean#L8-L38

import Mathlib
import Definitions.hex_19.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245 {s : ℕ} {c : MvPolynomial (Fin s) ℚ} (hc : c ≠ 0) :
    ∃ (N : ℕ) (y : Fin s → AlgebraicClosure ℚ), 0 < N ∧ (∀ j, y j ^ N = 1) ∧ aeval y c ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«exists_rootsOfUnity_eval_ne_zero» := P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245
