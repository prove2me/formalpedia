-- Prove2me | Theorems.hex_5b.hex_a9.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_sub
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:19.095153+00:00
-- url     : https://prove2.me/theorems/5ba902e5-6e48-5d99-a49c-462d12d36cd9
-- title:
--   Eval Poly sub (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_sub` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2276-L2281

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_sub (p q : List Int) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by sorry
