-- Prove2me | Theorems.hex_c8.hex_19.Thm_CatalyticNC2_sumOver_eq_sum_fun
-- name    : CatalyticNC2.sumOver_eq_sum_fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:38:31.535484+00:00
-- url     : https://prove2.me/theorems/c8192edd-2f51-5297-92a4-aa99af418b40
-- title:
--   Sums over states at a set of cuts as sums over assignments
-- statement:
--   Let $J$ be a set of cuts, $s$ a cut state and $F$ a table. The sum of $F$ over all cut states that agree with $s$ outside $J$ equals the sum, over all assignments $\tau$ of a state to each cut of $J$, of $F$ evaluated at the cut state that is $\tau$ on $J$ and $s$ elsewhere.
--
--   So such a sum has exactly $W^{|J|}$ terms, one for each tuple of states at the cuts of $J$, which is how a program enumerates it.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Gluing tables along shared boundaries" (summing over the shared state at every internal junction)

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem sumOver_eq_sum_fun {w W : ℕ} (J : Finset (Fin (w + 1))) (s : CutStates w W)
    (F : Table w W) :
    sumOver J s F =
      ∑ τ : (↥J → Fin W), F (fun c => if h : c ∈ J then τ ⟨c, h⟩ else s c) := by sorry

end CatalyticNC2
