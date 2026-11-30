-- Prove2me | Theorems.hex_58.hex_12.Thm_O3_finiteDataOGMGTrace_exact
-- name    : O3.finiteDataOGMGTrace_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:40.033807+00:00
-- url     : https://prove2.me/theorems/58122787-939a-4772-b5c4-cfca241494fc
-- title:
--   O3: finite Data OGMGTrace exact
-- statement:
--   The O3 construction uses the finite Data OGMGTrace exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L187-L198
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L187-L198

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.finiteDataOGMGTrace_exact {d n : ℕ} (oracle : PairOracle d)
    (newIterates : Fin n → Vec d) (terminalDescent : Vec d) :
    TraceExact oracle (finiteDataOGMGTrace oracle newIterates terminalDescent) := by sorry
