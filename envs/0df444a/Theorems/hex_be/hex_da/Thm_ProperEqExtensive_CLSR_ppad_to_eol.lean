-- Prove2me | Theorems.hex_be.hex_da.Thm_ProperEqExtensive_CLSR_ppad_to_eol
-- name    : ProperEqExtensive.CLSR.ppad_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:30.309648+00:00
-- url     : https://prove2.me/theorems/bedab066-480d-5d33-99e0-b2db1829ba00
-- title:
--   Linear-FIXP $\subseteq$ PPAD: exact PL fixed points reduce to End-of-Line
-- statement:
--   Linear-FIXP is contained in PPAD, in the End-of-Line form.
--
--   The PPAD problem of Definition 2.8 is: given a piecewise linear arithmetic circuit $f:[0,1]^n\to[0,1]^n$ (gates $+,-,\max,\min$, rational constants, and multiplication by constants), find an exact rational fixed point $x=f(x)$. Strings that encode no such circuit have every string as a solution.
--
--   The theorem states that this problem polynomial-time reduces to End-of-Line: given Boolean circuits $S,P:\{0,1\}^n\to\{0,1\}^n$ with $P(0^n)=0^n\ne S(0^n)$, find a string $x$ with $P(S(x))\ne x$, or with $S(P(x))\ne x$ and $x\ne0^n$.
--
--   This is the inclusion $\mathrm{Linear\text{-}FIXP}\subseteq\mathsf{PPAD}$ of Etessami and Yannakakis (2010). Together with Definition 2.8 it identifies the paper's PPAD with the class of problems reducible to End-of-Line, which is the form of PPAD used by Fearnley et al. (2023) in the proof of $\mathsf{CLS}=\mathsf{PPAD}\cap\mathsf{PLS}$. Theorem 5.7(4) relies on that equality.
--
--   **Formalization Note** Search problems are `TetrisHard.Rows.SearchProblem`. The source problem has every string valid and answer set `ppadProblem c`, and End-of-Line is `QuasiStrictNE.EndOfLine`.
-- source:
--   Etessami and Yannakakis, On the Complexity of Nash Equilibria and Other Fixed Points, SIAM J. Comput. 39(6), 2010, Section 5 (Linear-FIXP = PPAD); arXiv:2602.10096v1 Definition 2.8 and Theorem 5.7(4) (via Fearnley et al. 2023)

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

namespace ProperEqExtensive.CLSR

theorem ppad_to_eol :
    CardinalMatching.SearchReduces
      ⟨fun _ => True, fun c y => y ∈ ProperEqExtensive.ppadProblem c⟩ QuasiStrictNE.EndOfLine := by
  sorry

end ProperEqExtensive.CLSR
