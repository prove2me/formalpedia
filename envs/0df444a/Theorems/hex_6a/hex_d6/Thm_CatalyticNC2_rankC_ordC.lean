-- Prove2me | Theorems.hex_6a.hex_d6.Thm_CatalyticNC2_rankC_ordC
-- name    : CatalyticNC2.rankC_ordC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:54:07.056539+00:00
-- url     : https://prove2.me/theorems/6ad62e68-28db-5b9c-9e54-e7a9833fdaec
-- title:
--   Positions in the concrete listing: each position holds an element of the set
-- statement:
--   Let $X$ be a set of positions of size $2^{j+2}-1$ that is a union of at most $64$ physical intervals, and let $i<|X|$. Then the element at position $i$ of the concrete listing of $X$ belongs to $X$, and its position is $i$.
--
--   Together with the companion statement this says that the listing and the position function are inverse bijections between $\{0,\dots,|X|-1\}$ and $X$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (a cyclic ordering of $X$)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem rankC_ordC (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (i : ℕ) (hi : i < X.card) :
    ordC w hw X i ∈ X ∧ rankC X (ordC w hw X i) = i := by sorry

end CatalyticNC2
