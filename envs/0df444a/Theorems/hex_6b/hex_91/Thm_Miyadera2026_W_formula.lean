-- Prove2me | Theorems.hex_6b.hex_91.Thm_Miyadera2026_W_formula
-- name    : Miyadera2026.W_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:49:13.69652+00:00
-- url     : https://prove2.me/theorems/6b9115ba-663d-5341-8765-6bcb13b2fc06
-- title:
--   Theorem 4.1: exact formula for the proportional teacher
-- statement:
--   For every $n$ and question $i$, with $L=i$ and $M=n-1-i$: $W_i(n)=2F_LF_M+g(M,L)+g(L,M)$, where $g(m,x)=L_{x+1}$, $F_{x-1}$ or $-F_{x+3}$ according as $m\equiv0,1,2\pmod 3$ ($F$ Fibonacci, $L$ Lucas, extended to negative indices). Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Theorem 4.1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem W_formula (n : ℕ) (i : Fin n) :
    W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
      g i.val (n - 1 - i.val) := by sorry

end Miyadera2026
