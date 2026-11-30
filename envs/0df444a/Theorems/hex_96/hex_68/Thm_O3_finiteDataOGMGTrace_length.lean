-- Prove2me | Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
-- name    : O3.finiteDataOGMGTrace_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:33.462745+00:00
-- url     : https://prove2.me/theorems/96680605-d204-4a5a-a352-e54395f8361a
-- title:
--   O3: finite Data OGMGTrace length
-- statement:
--   The O3 construction uses the finite Data OGMGTrace length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L200-L203
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L200-L203

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.finiteDataOGMGTrace_length {d n : ℕ} (oracle : PairOracle d)
    (newIterates : Fin n → Vec d) (terminalDescent : Vec d) :
    (finiteDataOGMGTrace oracle newIterates terminalDescent).length = n + 1 := by sorry
