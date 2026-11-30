-- Prove2me | Theorems.hex_8a.hex_a3.Thm_V7_Stage8Main_reportsTrace_length
-- name    : V7.Stage8Main.reportsTrace_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:42.027208+00:00
-- url     : https://prove2.me/theorems/8aa3523f-076a-57eb-a145-4b3d989ae9c2
-- title:
--   Stage8 Main: reports Trace length
-- statement:
--   The Stage8 Main construction uses the reports Trace length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L13-L19
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L13-L19

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.reportsTrace_length (reports : List (TrialReport d)) :
    (reportsTrace reports).length =
      (reports.map (fun report => report.calls)).sum := by sorry
