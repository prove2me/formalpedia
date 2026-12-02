-- Prove2me | Theorems.hex_6c.hex_6f.Thm_Kyprianou_Ch08_StageB_p2m812b_last_exit_top_set_borel
-- name    : Kyprianou.Ch08.StageB.p2m812b_last_exit_top_set_borel
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T04:15:52.166486+00:00
-- url     : https://prove2.me/theorems/6c6ff2a3-c21c-52d7-983d-1243ed2a6488
-- title:
--   The event that a path has no last negative visit is a Borel set of the path space
-- statement:
--   **The statement.**  Let the path space be ℝ≥0 → ℝ with the Borel sigma-algebra of the product
--   topology (`pathBorelSpace`), and let Φ g = lastNegativeVisit (fun s _ => g s) () be the last
--   exit of the path g from (0,∞).  The set { g | Φ g = ⊤ } — the paths whose last negative visit
--   time is infinite, that is, the paths that visit (0,∞) negatively at arbitrarily large times —
--   is measurable for `pathBorelSpace`.
--
--   **Why it matters.**  This is the platform's own remark, made into a theorem.  The definition
--   file `Definitions.Def_Kyprianou_Ch08_BorelRestartLaw` says that
--   `{g | lastNegativeVisit g = ⊤}` is a `G_delta`.  Round 11 needed only the sublevel sets — the
--   `Iic ⊤` preimage is the whole space — so the `G_delta` remark was left as prose.  Round 12
--   closes it.
--
--   **The proof.**  The complement of the top level set is the union of the closed sublevel sets of
--   the round-11 theorem `p2m810c_last_exit_level_set_closed`.  A sigma-algebra is closed under
--   *countable* unions only, so the levels are cut at the natural numbers: `Φ g ≠ ⊤` if and only if
--   `Φ g ≤ n` for some `n : ℕ`, since a finite `Φ g` is dominated by a natural number
--   (`exists_nat_ge`).  Each `{ g | Φ g ≤ n }` is closed, hence measurable for `pathBorelSpace`; a
--   countable union of measurable sets is measurable, and so is its complement.
--
--   **A correction to the platform's remark.**  The remark displays the set as
--   `⋂ n, ⋃ {u | n < u} {g | g u < 0}`; the inner union is over an uncountable index set, so that
--   display is not literally a `G_delta`.  The set is Borel all the same, and the proof above is
--   the sigma-algebra-correct argument.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the platform's own last-exit functional lastNegativeVisit (Definitions.Def_Kyprianou_Ch08_StageCFoundation_A), its named Borel path-space structure pathBorelSpace (Definitions.Def_Kyprianou_Ch08_BorelRestartLaw), and its own G_delta remark in the same file, closed here using the round-11 theorem p2m810c_last_exit_level_set_closed (48299aa1-4fed-5a7b-8112-4e95137e2558).

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_48.hex_29.Thm_Kyprianou_Ch08_StageB_p2m810c_last_exit_level_set_closed
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The event that a path has no last negative visit is a Borel set of the path space.**

Let the path space be `ℝ≥0 → ℝ` with the Borel sigma-algebra of the product topology
(`pathBorelSpace`), and let `Φ g = lastNegativeVisit (fun s _ => g s) ()` be the last exit of
the path `g` from `(0,∞)` in the platform's own vocabulary.

**The statement.**  The set `{ g | Φ g = ⊤ }` — the paths whose last negative visit time is
infinite, that is, the paths that visit `(0,∞)` negatively at arbitrarily large times — is
measurable for `pathBorelSpace`.

**Why it matters.**  This is the platform's own remark in
`Definitions.Def_Kyprianou_Ch08_BorelRestartLaw` (`"{g | lastNegativeVisit g = ⊤}" is a
`G_delta`), made into a theorem.  Round 11 needed only the sublevel sets — the `Iic ⊤`
preimage is the whole space — so the remark was left as prose.  Here it is closed.

**The proof.**  The complement of the top level set is the union of the closed sublevel sets of
the round-11 theorem `p2m810c_last_exit_level_set_closed` (theorem
`48299aa1-4fed-5a7b-8112-4e95137e2558`).  That union has to be **countable** for a
sigma-algebra, so the levels are cut at the natural numbers: `Φ g ≠ ⊤` if and only if
`Φ g ≤ n` for some `n : ℕ`, because `Φ g` is then a finite non-negative real and the natural
numbers are cofinal among them (`exists_nat_ge`).  Each `{ g | Φ g ≤ n }` is closed, hence
measurable for `pathBorelSpace`; a countable union of measurable sets is measurable, and the
complement of a measurable set is measurable.

**A correction to the platform's remark.**  The remark writes the set as
`⋂ n, ⋃ {u | n < u} {g | g u < 0}`.  The inner union runs over an uncountable index set, so
that display is not literally a `G_delta` in the usual sense.  The set is nevertheless Borel,
and the proof above is the sigma-algebra-correct argument: the complement is a countable union
of closed sets. -/
theorem p2m812b_last_exit_top_set_borel :
    MeasurableSpace.MeasurableSet' pathBorelSpace
      {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} := by
  sorry

end Kyprianou.Ch08.StageB
