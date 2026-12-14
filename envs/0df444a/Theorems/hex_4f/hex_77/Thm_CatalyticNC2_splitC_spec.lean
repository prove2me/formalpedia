-- Prove2me | Theorems.hex_4f.hex_77.Thm_CatalyticNC2_splitC_spec
-- name    : CatalyticNC2.splitC_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:53:05.027777+00:00
-- url     : https://prove2.me/theorems/4f770221-8cac-5c3b-84e3-797e573c327e
-- title:
--   The long interval and the split point in the split listing
-- statement:
--   Let $S$ be a finite set of positions for which the split listing is used: $S$ has exactly $64$ right ends and contains $m+3$ consecutive positions, where $m=(|S|-1)/2$. Let $p,r$ be the ends of the long interval, $D=S\setminus\{p,\dots,r-1\}$ and $g$ the chosen right end. Then
--
--   1. $r\ge p+m+3$, every position from $p$ to $r-1$ lies in $S$, $r\notin S$, and $p-1\notin S$; so $\{p,\dots,r-1\}$ is a maximal interval of $S$ of length at least $m+3$;
--   2. the right ends of $D$ are the right ends of $S$ other than $r-1$;
--   3. $g$ is the smallest right end of $D$, and some element of $D$ is larger than $g$.
--
--   These are the properties of the split data on which the proof that the listing is balanced relies.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (construction of the ordering)

import Mathlib
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem splitC_spec (S : Finset ℕ) (h : useSplit S) :
    splitP S + halfCard S + 3 ≤ splitR S ∧
    (∀ y, splitP S ≤ y → y < splitR S → y ∈ S) ∧
    splitR S ∉ S ∧
    (∀ x ∈ S, x + 1 ≠ splitP S) ∧
    rightEnds (splitD S) = (rightEnds S).erase (splitR S - 1) ∧
    splitG S ∈ rightEnds (splitD S) ∧
    (∀ y ∈ rightEnds (splitD S), splitG S ≤ y) ∧
    (∃ y ∈ splitD S, splitG S < y) := by sorry

end CatalyticNC2
