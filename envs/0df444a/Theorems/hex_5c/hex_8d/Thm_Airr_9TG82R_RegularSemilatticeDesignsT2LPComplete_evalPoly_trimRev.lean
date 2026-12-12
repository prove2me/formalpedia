-- Prove2me | Theorems.hex_5c.hex_8d.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_trimRev
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_trimRev
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:30.985431+00:00
-- url     : https://prove2.me/theorems/5c8d2d5b-6efa-5b73-8c10-d29f6db89089
-- title:
--   Eval Poly trim Rev (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_trimRev` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2299-L2311

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_trimRev (r : List Int) (x : Int) :
    evalPoly (polyTrimRev r).reverse x = evalPoly r.reverse x := by sorry
