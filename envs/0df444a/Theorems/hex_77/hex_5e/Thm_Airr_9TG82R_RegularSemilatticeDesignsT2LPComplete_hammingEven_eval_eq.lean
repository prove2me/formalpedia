-- Prove2me | Theorems.hex_77.hex_5e.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_hammingEven_eval_eq
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hammingEven_eval_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:15:07.197146+00:00
-- url     : https://prove2.me/theorems/775e6019-b564-58c5-922a-0af8f3c9075d
-- title:
--   Hamming Even eval eq (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hammingEven_eval_eq` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2410-L2444

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hammingEven_eval_eq (r t : Nat) (hr : 1 ≤ r) :
    let j := r + t
    evalPoly (hammingEvenDiffPoly r) (t : Int) =
      (factNat r : Int) *
        (((powNat 2 r : Int) *
          ((binomNat (j - 1) r : Int) * (j : Int) + (binomNat j r : Int) * ((j : Int) + 1) +
           (binomNat (2 * j) r : Int))) -
         (2 * (j : Int) + 2) * (binomNat (2 * j) r : Int)) := by sorry
