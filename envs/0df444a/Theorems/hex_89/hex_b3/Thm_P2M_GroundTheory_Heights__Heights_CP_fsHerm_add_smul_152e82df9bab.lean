-- Prove2me | Theorems.hex_89.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:17.153726+00:00
-- url     : https://prove2.me/theorems/89b30e70-0db5-49b2-8c10-e2ffc91f735e
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Herm add smul 152e82df9bab: P2 M Ground Theory Heights  Heights CP fs Herm add smul 152e82df9bab
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Herm add smul 152e82df9bab construction uses the P2 M Ground Theory Heights  Heights CP fs Herm add smul 152e82df9bab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L47-L51

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab (p V W : Fin (N + 1) → ℂ) (a b : ℂ) :
    fsHerm p (V + a • p) (W + b • p) = fsHerm p V W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsHerm_add_smul» := P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab
