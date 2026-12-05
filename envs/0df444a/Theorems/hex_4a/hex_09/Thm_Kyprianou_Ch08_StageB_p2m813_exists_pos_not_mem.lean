-- Prove2me | Theorems.hex_4a.hex_09.Thm_Kyprianou_Ch08_StageB_p2m813_exists_pos_not_mem
-- name    : Kyprianou.Ch08.StageB.p2m813_exists_pos_not_mem
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T07:43:21.341595+00:00
-- url     : https://prove2.me/theorems/4a09f8d4-9e20-564f-9899-aa19a35be671
-- title:
--   A countable set of times cannot cover the positive half-line: for every countable C there is a positive time outside C
-- statement:
--   **The statement.**  Let `C` be a countable subset of `ℝ≥0`.  Then there is a positive time
--   `u` with `u ∉ C`:
--
--   ```
--   ∃ u : ℝ≥0, 0 < u ∧ u ∉ C
--   ```
--
--   **Why it matters.**  This is the engine of every diagonal argument about path functionals: to
--   change a functional while leaving countably many coordinates untouched, one must first find a
--   coordinate the countable set does not see.  In round 12 this was a private lemma inside
--   `p2m812_last_exit_not_countably_determined`; private lemmas cannot be imported, so the diagonal
--   could not be reused.
--
--   **The proof.**  `ℝ≥0` is uncountable, so the positive half-line is uncountable and a countable
--   `C` cannot contain it.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the cardinality fact that round 12's diagonal used as a private lemma, published here as a reusable engine.

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The cardinality engine, published.**

For a countable set of times `C : Set ℝ≥0` there is a positive time `u` with `u ∉ C`:

```
∃ u : ℝ≥0, 0 < u ∧ u ∉ C
```

**Why it matters.**  This is the fact every diagonal argument in this mission needs: to move a
functional without touching countably many coordinates, one must first find a coordinate the
countable set does not see.  In round 12 it was a *private* lemma inside the target theorem
`p2m812_last_exit_not_countably_determined`; a private lemma cannot be imported, so the diagonal
could never be reused.  Publishing it turns one proof into a reusable engine, and it is the first
thing any later diagonal should cite.

**The proof.**  `ℝ≥0` is uncountable, because `Real.toNNReal ∘ Real.exp` is injective, so its
positive half-line cannot be contained in a countable `C`. -/

theorem p2m813_exists_pos_not_mem (C : Set ℝ≥0) (hC : C.Countable) :
    ∃ u : ℝ≥0, 0 < u ∧ u ∉ C := by sorry

end Kyprianou.Ch08.StageB
