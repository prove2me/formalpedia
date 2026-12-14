-- Prove2me | Theorems.hex_58.hex_e7.Thm_CatalyticNC2_splitC_unique
-- name    : CatalyticNC2.splitC_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:53:27.975799+00:00
-- url     : https://prove2.me/theorems/58e7e9c9-69ba-5220-80aa-9954eb946f59
-- title:
--   The long interval of the split listing is unique
-- statement:
--   Let $S$ be a finite set of positions and $m=(|S|-1)/2$. Then $S$ contains $m+3$ consecutive positions if and only if it has a maximal interval $\{a,\dots,b-1\}$ of length at least $m+3$; and every such maximal interval is the long interval $\{p,\dots,r-1\}$ of the split listing.
--
--   So a program can find $p$ and $r$ by looking for the first maximal interval of length at least $m+3$ in a left-to-right scan.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (construction of the ordering)

import Mathlib
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem splitC_unique (S : Finset ℕ) :
    ((longStarts S).Nonempty ↔
      ∃ a b, a + halfCard S + 3 ≤ b ∧ (∀ y, a ≤ y → y < b → y ∈ S) ∧ b ∉ S ∧
        ∀ x ∈ S, x + 1 ≠ a) ∧
    ∀ a b, a + halfCard S + 3 ≤ b → (∀ y, a ≤ y → y < b → y ∈ S) → b ∉ S →
      (∀ x ∈ S, x + 1 ≠ a) → splitP S = a ∧ splitR S = b := by sorry

end CatalyticNC2
