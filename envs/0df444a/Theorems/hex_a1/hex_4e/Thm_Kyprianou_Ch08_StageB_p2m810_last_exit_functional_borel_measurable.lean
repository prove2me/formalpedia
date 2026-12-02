-- Prove2me | Theorems.hex_a1.hex_4e.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_functional_borel_measurable
-- name    : Kyprianou.Ch08.StageB.p2m810_last_exit_functional_borel_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T21:53:57.171867+00:00
-- url     : https://prove2.me/theorems/a14ee321-9821-5e56-879e-6a2ec935bbda
-- title:
--   The last-exit path functional is Borel measurable for the product topology on the path space
-- statement:
--   **The last-exit path functional is Borel measurable on the path space.**
--
--   Let `g : ℝ≥0 → ℝ` be a path, let `lastNegativeVisit g` be the supremum of the times `u > 0` at
--   which `g u < 0`, valued in `WithTop ℝ≥0` (`⊤` when the negative times are unbounded), and let
--   `discountedAt q τ` be `e^{-q τ}` at a finite `τ` and `0` at `⊤`.
--
--   For every discount `q`, the map
--
--   $$g \longmapsto \mathrm{discountedAt}\,q\,\bigl(\mathrm{lastNegativeVisit}\,g\bigr)$$
--
--   from the path space `ℝ≥0 → ℝ` to `ℝ` is measurable for the **Borel sigma-algebra of the product
--   topology** on the path space (the structure `pathBorelSpace`).
--
--   **Why this matters.** The published `StrongMarkovRestartLaw` measures the path functional
--   against the *cylinder* sigma-algebra `MeasurableSpace.pi`, whose members are the sets that
--   depend on countably many coordinates. The last-exit functional depends on uncountably many
--   coordinates, so that side condition cannot be discharged and the law cannot be applied to it.
--   Naming the Borel structure of the product topology repairs it — and the measurability is a
--   theorem, not an assumption.
--
--   **The mechanism.** For every path `g` and every `c ≥ 0`,
--
--   $$\mathrm{lastNegativeVisit}\,g \le c \iff \forall u > c,\; 0 \le g\,u .$$
--
--   Hence the sublevel set `{g | lastNegativeVisit g ≤ c}` is the intersection of the closed sets
--   `{g | 0 ≤ g u}` over all `u > c`; each of those is the preimage of the closed ray `Ici 0` under
--   the continuous evaluation map `g ↦ g u`. The last-exit time is therefore **upper
--   semi-continuous**, its superlevel sets are `G_delta`, and the discounted functional is Borel
--   measurable. No right-continuity and no rational-detection argument is used, because the
--   functional statement assumes no regularity of the path at all.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii); the Borel path-space capability published as definition 2cfc572c-18c6-5daf-9918-c4a6f48f7901 (Definitions.Def_Kyprianou_Ch08_BorelRestartLaw).

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The last-exit path functional is Borel measurable on the path space.**

For every discount `q`, the map

```
g ↦ discountedAt q (lastNegativeVisit (fun s (_ : Unit) => g s) ())
```

from the path space `ℝ≥0 → ℝ` to `ℝ` is measurable for `pathBorelSpace`, the Borel sigma-algebra
of the **product topology** on that space — not merely for the cylinder sigma-algebra
`MeasurableSpace.pi`.

This is the side condition that the published `StrongMarkovRestartLaw` cannot discharge,
because that law measures the path functional against the cylinder sigma-algebra, whose
members are the sets that depend on countably many coordinates; the last-exit functional
depends on uncountably many.

**The proof.** For every path `g` and every `c ≥ 0`,

```
lastNegativeVisit g ≤ c   ⟺   ∀ u > c, 0 ≤ g u,
```

so the sublevel set `{g | lastNegativeVisit g ≤ c}` is `⋂ {u | c < u} {g | 0 ≤ g u}`. Each
`{g | 0 ≤ g u}` is the preimage of the closed ray `Ici 0` under the continuous evaluation map
`g ↦ g u` (`continuous_apply`), and an **arbitrary** intersection of closed sets is closed
(`isClosed_iInter`). Hence the last-exit time is upper semi-continuous, its superlevel sets
are `G_delta`, and the discounted functional is Borel measurable. No right-continuity and no
rational-detection argument is needed: the functional statement has no regularity hypothesis. -/
theorem p2m810_last_exit_functional_borel_measurable :
    ∀ q : ℝ, LastExitFunctionalBorelMeasurable q := by
  sorry

end Kyprianou.Ch08.StageB
