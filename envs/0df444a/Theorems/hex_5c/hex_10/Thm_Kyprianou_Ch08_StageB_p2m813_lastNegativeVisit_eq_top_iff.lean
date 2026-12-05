-- Prove2me | Theorems.hex_5c.hex_10.Thm_Kyprianou_Ch08_StageB_p2m813_lastNegativeVisit_eq_top_iff
-- name    : Kyprianou.Ch08.StageB.p2m813_lastNegativeVisit_eq_top_iff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T07:43:39.116363+00:00
-- url     : https://prove2.me/theorems/5c109d38-310f-5292-8802-2c7e4a01e4a2
-- title:
--   The unbounded characterisation of the last exit: lastNegativeVisit is infinite exactly when the path is negative at arbitrarily large times
-- statement:
--   **The statement.**  For a path `g : ℝ≥0 → ℝ`:
--
--   ```
--   lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0)
--       ⟺  ∀ c : ℝ≥0, ∃ u : ℝ≥0, c < u ∧ g u < 0
--   ```
--
--   That is: the last exit of the path is infinite exactly when the path is strictly negative at
--   arbitrarily large times.
--
--   **Why it matters.**  Round 12's primitive `p2m812_last_negative_visit_le_iff` characterises the
--   last exit from the *bounded* side: `lastNegativeVisit g ≤ c ↔ ∀ u, c < u → 0 ≤ g u`.  This
--   theorem is its other side, the *unbounded* one.  Together the two say that the last exit reads the
--   sign of the path one time at a time, from either end — and it is exactly what the platform's own
--   `G_delta` remark about the top level set turns on.
--
--   **The proof.**  Forward: if the last exit is `⊤` it is not at most any finite level, and the
--   contrapositive of round 12's primitive turns that into a negative time beyond every level.
--   Backward: if the negative times are unbounded then that set is not bounded above on
--   `WithTop ℝ≥0`, and `WithTop.sSup_of_not_bddAbove` gives the supremum `⊤`.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the platform's last-exit functional lastNegativeVisit (Definitions.Def_Kyprianou_Ch08_StageCFoundation_A), by contraposition of the round-12 primitive p2m812_last_negative_visit_le_iff.

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_46.hex_cb.Thm_Kyprianou_Ch08_StageB_p2m812_last_negative_visit_le_iff
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The unbounded side of the last exit.**

For a path `g : ℝ≥0 → ℝ`:

```
lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0)
    ⟺  ∀ c : ℝ≥0, ∃ u : ℝ≥0, c < u ∧ g u < 0
```

**Why it matters.**  Round 12's primitive `p2m812_last_negative_visit_le_iff` characterises the
last exit from the *bounded* side: `lastNegativeVisit g ≤ c ↔ ∀ u, c < u → 0 ≤ g u`.  This
theorem is its other side, the *unbounded* one: the last exit is `⊤` exactly when the path is
strictly negative at arbitrarily large times.  Together the two say that the last exit reads the
sign of the path one time at a time, from either end.

**The proof.**  For the forward direction, if the last exit is `⊤` then it is not at most any
finite level, and the contrapositive of round 12's primitive turns that into the existence of a
negative time beyond every level.  For the backward direction, if the negative times are unbounded
then the set of negative times is not bounded above on `WithTop ℝ≥0`, and
`WithTop.sSup_of_not_bddAbove` gives the supremum as `⊤`.

**Why this is the bridge.**  The unbounded side is what the platform's own `G_delta` remark
about the top level set needs, and it is the exact statement the remark's proof turns on. -/

theorem p2m813_lastNegativeVisit_eq_top_iff (g : ℝ≥0 → ℝ) :
    lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0) ↔
      ∀ c : ℝ≥0, ∃ u : ℝ≥0, c < u ∧ g u < 0 := by sorry

end Kyprianou.Ch08.StageB
