-- Prove2me | Theorems.hex_b4.hex_ad.Thm_V7_Stage1E03_eval_full_eq_source
-- name    : V7.Stage1E03.eval_full_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:36.927551+00:00
-- url     : https://prove2.me/theorems/b4ad1a6f-4434-57c3-81ce-9335066146d0
-- title:
--   Stage1 E03: eval full eq source
-- statement:
--   The Stage1 E03 construction uses the eval full eq source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L268-L275
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L268-L275

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable

theorem V7.Stage1E03.eval_full_eq_source (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (hn : 0 < n) :
    Program.eval inst.oracle (phaseABudget n n)
      (phaseAProgram eps M x0 n 0 ⟨x0, 0⟩ none [] n) [] =
      sourcePhaseAReport inst eps M n 0 n := by sorry
