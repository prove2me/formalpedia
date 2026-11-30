-- Prove2me | Theorems.hex_86.hex_4f.Thm_V7_Stage5AboveTwoLowerS5F_query_chronology
-- name    : V7.Stage5AboveTwoLowerS5F.query_chronology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T17:57:55.658308+00:00
-- url     : https://prove2.me/theorems/864f9404-f485-5139-b44e-b0a403ea9723
-- title:
--   Stage5 Above Two Lower S5 F: query chronology
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the query chronology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixSync.lean#L22-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixSync.lean#L22-L27

import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.query_chronology (P : PrefixParameters p d T) (t : ℕ) :
    query P t = if t = 0 then 0 else
      P.algorithm.nextQuery 0
        ((List.range t).map
          (fun s => (partialOracle P s).observe (query P s))) := by sorry
