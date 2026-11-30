-- Prove2me | Theorems.hex_9d.hex_00.Thm_P2M_GroundTheory_Heights__Heights_isChowForm_iff_656fe0f0fba5
-- name    : P2M_GroundTheory_Heights__Heights_isChowForm_iff_656fe0f0fba5
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:44:13.731989+00:00
-- url     : https://prove2.me/theorems/9d006c34-f0b1-4cc7-a0ab-4ba007086a35
-- title:
--   P2 M Ground Theory Heights  Heights is Chow Form iff 656fe0f0fba5: P2 M Ground Theory Heights  Heights is Chow Form iff 656fe0f0fba5
-- statement:
--   The P2 M Ground Theory Heights  Heights is Chow Form iff 656fe0f0fba5 construction uses the P2 M Ground Theory Heights  Heights is Chow Form iff 656fe0f0fba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PChowFormSection.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PChowFormSection.lean#L18-L29

import Mathlib
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_bd.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChowFormSection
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
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_isChowForm_iff_656fe0f0fba5 {P : Ideal (MvPolynomial (Fin n) F)} {k : ℕ}
    {g : MvPolynomial (Fin k × Fin n) F} :
    IsChowForm P k g ↔ g ≠ 0 ∧ incIdeal P k = Ideal.span {g} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isChowForm_iff» := P2M_GroundTheory_Heights__Heights_isChowForm_iff_656fe0f0fba5
