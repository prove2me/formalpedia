-- Prove2me | Theorems.hex_7e.hex_f1.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_length
-- name    : PolyTimeMBLG.Monotone.Alg.chooseOut_length
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:29.521053+00:00
-- url     : https://prove2.me/theorems/7ef12b1b-ff73-421f-b4ed-b6ab9c61f2ff
-- title:
--   The generator's output has length $n$
-- statement:
--   For every list $S$ of words in $\{0,1\}^n$ (given as bit lists of length $n$) and every history list `hist`, the output `chooseOut n S hist` of the generator of Theorem 11 is a bit list of length exactly $n$.
--
--   This lets the raw list output be identified with a word of $\{0,1\}^n$.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator

namespace PolyTimeMBLG.Monotone.Alg

theorem chooseOut_length {n : ℕ} (S : List (Fin n → Bool)) (hist : List (List Bool)) :
    (chooseOut n (S.map List.ofFn) hist).length = n := by sorry

end PolyTimeMBLG.Monotone.Alg
