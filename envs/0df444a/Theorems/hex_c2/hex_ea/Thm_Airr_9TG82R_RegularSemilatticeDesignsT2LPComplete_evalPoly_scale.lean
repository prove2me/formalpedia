-- Prove2me | Theorems.hex_c2.hex_ea.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_scale
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:13:12.782697+00:00
-- url     : https://prove2.me/theorems/c2ea1dd2-53a1-522d-a390-dc47436534ed
-- title:
--   Eval Poly scale (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_scale` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2267-L2274

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_scale (c : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by sorry
