-- Prove2me | Theorems.hex_9d.hex_bc.Thm_CatalyticNC2_mem_childArc_ordC
-- name    : CatalyticNC2.mem_childArc_ordC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:54:20.106601+00:00
-- url     : https://prove2.me/theorems/9dbc8808-1fac-53e5-bd6d-2d7ef8720dc8
-- title:
--   Membership in a child arc of the concrete listing, by positions
-- statement:
--   Let $X$ be a set of positions of size $N=2^{j+2}-1$ that is a union of at most $64$ physical intervals, let $k=2^{j+1}-1$, and let $q$ be a pivot index. A position $x$ belongs to the child arc $B_q=\{x_{q+1},\dots,x_{q+k}\}$ of the concrete listing of $X$ if and only if $x\in X$ and
--
--   $$\bigl(\operatorname{pos}(x)+N-((q+1)\bmod N)\bigr)\bmod N<k,$$
--
--   where $\operatorname{pos}(x)$ is the position of $x$ in the listing.
--
--   So during a left-to-right scan a program can decide, from the position of each element, to which of the three pieces $B_q$, $\{x_q\}$, $B_{q+k}$ it belongs.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 6, Section 3, paragraph "The pivot operator" (the children $B_q$ and $B_{q+k}$)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem mem_childArc_ordC (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (q : ℕ) (x : Fin w) :
    x ∈ childArc (ordC w hw X) X.card (2 ^ (j + 1) - 1) q ↔
      x ∈ X ∧ (rankC X x + X.card - (q + 1) % X.card) % X.card < 2 ^ (j + 1) - 1 := by sorry

end CatalyticNC2
