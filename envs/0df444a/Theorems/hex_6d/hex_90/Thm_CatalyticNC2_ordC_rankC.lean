-- Prove2me | Theorems.hex_6d.hex_90.Thm_CatalyticNC2_ordC_rankC
-- name    : CatalyticNC2.ordC_rankC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:53:53.700057+00:00
-- url     : https://prove2.me/theorems/6d90e7d6-0ef2-5259-81fe-f273ee9ee919
-- title:
--   Positions in the concrete listing: each element sits at its own position
-- statement:
--   Let $X$ be a set of positions of size $2^{j+2}-1$ that is a union of at most $64$ physical intervals, and let $x\in X$. Then the position of $x$ in the concrete listing of $X$ is less than $|X|$, the element listed at that position is $x$, and no other element of $X$ has the same position.
--
--   So the position function is a bijection from $X$ onto $\{0,\dots,|X|-1\}$, and the listing has no repetition.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (a cyclic ordering of $X$)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem ordC_rankC (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (x : Fin w) (hx : x ∈ X) :
    rankC X x < X.card ∧ ordC w hw X (rankC X x) = x ∧
      ∀ y ∈ X, rankC X x = rankC X y → x = y := by sorry

end CatalyticNC2
