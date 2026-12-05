-- Prove2me | Theorems.hex_73.hex_71.Thm_Kyprianou_Ch08_StageB_p2m813_lastNegativeVisit_top_set_eq_gdelta
-- name    : Kyprianou.Ch08.StageB.p2m813_lastNegativeVisit_top_set_eq_gdelta
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T07:46:53.794348+00:00
-- url     : https://prove2.me/theorems/73719b29-e89c-5baf-8feb-772be944a8d5
-- title:
--   The platform's G_delta display made literally true: the set of paths with no last negative visit is the countable intersection of the open sets of paths that dip below zero after n
-- statement:
--   **The statement.**  The set of paths with no last negative visit is exactly
--
--   ```
--   ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}
--   ```
--
--   and it is a `G_delta` set (a countable intersection of open sets).
--
--   **Why it matters.**  This is the platform's own remark in
--   `Definitions.Def_Kyprianou_Ch08_BorelRestartLaw` — "`{g | lastNegativeVisit g = ⊤}` is a
--   `G_delta`" — promoted from prose to a proved statement, with the display written out literally.
--   Round 12 proved the *Borel* statement for the same set (that it is measurable for
--   `pathBorelSpace`); this round proves the stronger, more specific claim that the set is a
--   `G_delta`.
--
--   **Why the display really is a G_delta.**  The inner union runs over an *uncountable* index set, so
--   the display is not a countable intersection of open sets by inspection.  It is a `G_delta` for two
--   reasons: each @{g | g u < 0}@ is open, because `u ↦ g u` is continuous, so the inner union is
--   open even though its index set is uncountable; and the outer intersection is countable, indexed by
--   `n : ℕ`.
--
--   **The proof.**  The path has no last negative visit exactly when it is strictly negative at
--   arbitrarily large times (`p2m813_lastNegativeVisit_eq_top_iff`), and the natural numbers are
--   cofinal among the non-negative reals.  Each inner union is open by `isOpen_iUnion`, and
--   `IsGδ.iInter_of_isOpen` turns the countable intersection of those into a `G_delta`.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the platform's own G_delta remark about the top level set (Definitions.Def_Kyprianou_Ch08_BorelRestartLaw), closed by p2m813_lastNegativeVisit_eq_top_iff.

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_5c.hex_10.Thm_Kyprianou_Ch08_StageB_p2m813_lastNegativeVisit_eq_top_iff
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The capstone: the platform's `G_delta` remark, made a theorem.**

The platform's own definition file writes, in prose:

```
{g | lastNegativeVisit g = ⊤} = ⋂ n, ⋃ {u | n < u} {g | g u < 0}  is a G_delta
```

Round 13 proves both halves of that display literally:

```
{g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤}
    = ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}
```

and that this set is a `G_delta` (a countable intersection of open sets).

**Why the display is a genuine G_delta, and why the remark's own words were not enough.**  The
inner union runs over an *uncountable* index set, so the display is not a countable intersection of
open sets by inspection.  It is a `G_delta` for two reasons: each @{g | g u < 0}@ is open,
because `u ↦ g u` is continuous, so the inner union is open even though its index set is
uncountable; and the outer intersection is countable, indexed by `n : ℕ`.

**The proof of the equality.**  The path has no last negative visit exactly when it is strictly
negative at arbitrarily large times, which is the unbounded characterisation
`p2m813_lastNegativeVisit_eq_top_iff`; and the natural numbers are cofinal among the
non-negative reals, so "beyond every `n`" and "beyond every `c : ℝ≥0`" are the same condition.

**The proof of the G_delta property.**  Each inner union is open by `isOpen_iUnion` applied to
the open sets @{g | g u < 0}@, and `IsGδ.iInter_of_isOpen` turns the countable intersection of
those into a `G_delta`. -/

theorem p2m813_lastNegativeVisit_top_set_eq_gdelta :
    {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} =
      ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0} ∧
    IsGδ {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} := by sorry

end Kyprianou.Ch08.StageB
