-- Prove2me | Theorems.hex_87.hex_30.Thm_CatalyticNC2_exists_balanced_system
-- name    : CatalyticNC2.exists_balanced_system
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:38:35.596862+00:00
-- url     : https://prove2.me/theorems/87304c9e-fa45-5397-a8a0-1d20dca1dc7e
-- title:
--   A balanced system of cyclic orders exists
-- statement:
--   This is the form of the Balanced-Order Lemma used by the level operators.
--
--   Let $w\ge 1$. There is a choice of a cyclic list $\mathrm{ord}(X)$ for every set $X$ of positions in $\{0,\dots,w-1\}$ such that, for every $j\ge 0$ and every set $X$ of size $2^{j+2}-1$ that is a union of at most $64$ physical intervals, the list $\mathrm{ord}(X)$ enumerates $X$ without repetition and each of its arcs
--
--   $$B_q=\{x_{q+1},\dots,x_{q+k}\},\qquad k=2^{j+1}-1,$$
--
--   has size $2^{j+1}-1$ and is a union of at most $64$ physical intervals.
--
--   So every child of a set in $F_{j+2}$ belongs to $F_{j+1}$, which is what lets one bank per level serve all sets of that level.
--
--   **Formalization Note** The hypothesis $w\ge 1$ is needed only because a cyclic list is a function into the set of positions, which is empty for $w=0$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1, as used on p. 7, Section 4 ("By Lemma 2.1, every child of a set in $F_{j+1}$ belongs to $F_j$")

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator

namespace CatalyticNC2

theorem exists_balanced_system (w : ℕ) (hw : 1 ≤ w) :
    ∃ ord : Finset (Fin w) → ℕ → Fin w, IsBalancedSystem ord := by sorry

end CatalyticNC2
