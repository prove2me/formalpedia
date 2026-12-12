-- Prove2me | Theorems.hex_a6.hex_00.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_dualPoly4s1_at_zero
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.dualPoly4s1_at_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:13:55.117232+00:00
-- url     : https://prove2.me/theorems/a6003688-8713-5c87-bf2a-ba703d546625
-- title:
--   Dual Poly4s1 at zero (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.dualPoly4s1_at_zero` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2871-L2879

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.dualPoly4s1_at_zero (s : Nat) :
    dualPoly4s1 s 0 = 4 * (s : Int) * (4 * (s : Int) + 4) := by sorry
