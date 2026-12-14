-- Prove2me | Theorems.hex_53.hex_f7.Thm_CatalyticNC2_trueTable_univ
-- name    : CatalyticNC2.trueTable_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:38:06.875364+00:00
-- url     : https://prove2.me/theorems/53f736a7-43fb-5f55-8b31-0bd04ca95486
-- title:
--   The joint transition table of all positions is the matrix product
-- statement:
--   This identifies the joint transition table of the full set of positions with the ordinary product of the matrices.
--
--   Let $M_0,\dots,M_{w-1}$ be $W\times W$ matrices over $\mathbb{F}_2$ and let $s$ be a cut state. Then the joint transition table of $X=\{0,\dots,w-1\}$ depends only on the states at the first and the last cut, and
--
--   $$T_{\{0,\dots,w-1\}}(s)=\bigl(M_0M_1\cdots M_{w-1}\bigr)_{s_0,\;s_w}.$$
--
--   This is the case $r=1$ of the definition of joint transition tables, and it is how the output of the top level of the algorithm is read as an entry of the matrix product.
--
--   **Formalization Note** For $w=0$ the product is the identity matrix and the table is constantly $1$ on the single cut.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Joint transition tables" (the case of a single interval)

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem trueTable_univ {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (s : CutStates w W) :
    trueTable M Finset.univ s = (List.ofFn M).prod (s 0) (s (Fin.last w)) := by sorry

end CatalyticNC2
