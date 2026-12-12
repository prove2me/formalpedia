-- Prove2me | Theorems.hex_ca.hex_ad.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_johnsonOdd_eval_eq
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnsonOdd_eval_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:15:25.222828+00:00
-- url     : https://prove2.me/theorems/caad4216-9f44-568e-a2d8-85335f5f69c7
-- title:
--   Johnson Odd eval eq (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnsonOdd_eval_eq` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2517-L2558

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnsonOdd_eval_eq (r p0 t : Nat) :
    let p := p0 + t
    let m := 2 * p + 1
    evalPoly (johnsonOddDiffPoly r p0) (t : Int) =
      ((factNat r : Int) * (factNat r : Int)) *
        ((((binomNat p r : Int) * ((2 * (p : Int) + 1) * (3 * (p : Int) + 1)) +
           (binomNat (p + 1) r : Int) * (((p : Int) + 1) * (2 * (p : Int) + 1)) +
           (binomNat m r : Int) * (2 * (p : Int))) * (binomNat (2 * m) r : Int)) -
         (2 * ((binomNat m r : Int) * (binomNat m r : Int) * (((p : Int) + 1) * (4 * (p : Int) + 1))))) := by sorry
