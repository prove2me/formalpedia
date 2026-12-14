-- Prove2me | Theorems.hex_a4.hex_78.Thm_CatalyticNC2_schedule_restores
-- name    : CatalyticNC2.schedule_restores
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:59:13.9982+00:00
-- url     : https://prove2.me/theorems/a4782ffc-2090-51bf-88ec-ab4149a99401
-- title:
--   Exact restoration in $4d-4$ source calls
-- statement:
--   This is the restoration property of the descent-and-ascent schedule, in an abstract form.
--
--   Let $V$ and $\beta$ be vector spaces over $\mathbb{F}_2$, let $d\ge 2$, and let $A_j:\beta\times V\to\beta$ and $T_j:V\to\beta$ be given for every level $j$. Assume
--
--   1. (base level) $A_1(Y,v)=T_1(v)$ for all $Y,v$;
--   2. (affine in the hidden vector) $A_j(Y,v)=A_j(Y,0)+A_j(Y,r)+A_j(Y,r+v)$ for all $j,Y,r,v$;
--   3. (pivot identity) $A_j(Y,v)+A_j\bigl(Y+T_{j-1}(v),v\bigr)=T_j(v)$ for all $j\ge 2$ and all $Y,v$.
--
--   Start from any buffer $R$ and any banks $(Y_j)_j$, fix a hidden vector $h$, and run the full schedule for top level $d$: the level-$d$ pass followed by the level-$(d-1)$ pass. Then
--
--   $$R'=R,\qquad Y'_j=Y_j\ \ (j\ne d),\qquad Y'_d=Y_d+T_d(h),$$
--
--   and the schedule consists of exactly $4d-4$ steps, each making one source call.
--
--   So the caller's output bank receives the true top-level table, every interior bank and the buffer are restored exactly, and the cost is $4d-4$ calls to the level below, whatever the initial contents were.
--
--   **Formalization Note** The source describes this as an algorithm on tables; here the levels are abstract. Hypothesis 2 is the three-point form of "affine in $h$", and hypothesis 3 is the Pivot Identity for the level operators.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7 to 8, Section 4, paragraphs "The general d-level algorithm" and "Exact restoration in 4d - 4 calls"

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule

namespace CatalyticNC2

theorem schedule_restores {V β : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup β] [Module (ZMod 2) β]
    (A : ℕ → β → V → β) (T : ℕ → V → β) (d : ℕ) (hd : 2 ≤ d)
    (hbase : ∀ (Y : β) (v : V), A 1 Y v = T 1 v)
    (haff : ∀ (j : ℕ) (Y : β) (r v : V), A j Y v = A j Y 0 + A j Y r + A j Y (r + v))
    (hpivot : ∀ j, 2 ≤ j → ∀ (Y : β) (v : V), A j Y v + A j (Y + T (j - 1) v) v = T j v)
    (h : V) (s : SchedState V β) :
    (runLevels A h (fullSchedule d) s).buf = s.buf ∧
      (∀ j, j ≠ d → (runLevels A h (fullSchedule d) s).bank j = s.bank j) ∧
      (runLevels A h (fullSchedule d) s).bank d = s.bank d + T d h ∧
      (fullSchedule d).length = 4 * d - 4 := by sorry

end CatalyticNC2
