-- Prove2me | Theorems.hex_c3.hex_c0.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_pos_of_pos_mul_pos
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.pos_of_pos_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:13:40.763204+00:00
-- url     : https://prove2.me/theorems/c3c0633a-b8cc-5ddd-b106-6c816b6843a7
-- title:
--   Pos of pos mul pos (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.pos_of_pos_mul_pos` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2560-L2569

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.pos_of_pos_mul_pos {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by sorry
