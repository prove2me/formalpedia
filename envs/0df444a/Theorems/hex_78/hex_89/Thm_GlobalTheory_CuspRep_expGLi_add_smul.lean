-- Prove2me | Theorems.hex_78.hex_89.Thm_GlobalTheory_CuspRep_expGLi_add_smul
-- name    : GlobalTheory.CuspRep.expGLi_add_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:16.914974+00:00
-- url     : https://prove2.me/theorems/7889ab3e-967d-57d1-b8d4-d3186676b389
-- title:
--   Cusp Rep: exp GLi add smul
-- statement:
--   The Cusp Rep construction uses the exp GLi add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpGLiAddSmul.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpGLiAddSmul.lean#L18-L22

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CuspRep.expGLi_add_smul (a : ℕ) (X : Matrix (Fin a) (Fin a) (Cinf E)) (s t : ℝ) :
    expGLi a ((s + t) • X) = expGLi a (s • X) * expGLi a (t • X) := by sorry
