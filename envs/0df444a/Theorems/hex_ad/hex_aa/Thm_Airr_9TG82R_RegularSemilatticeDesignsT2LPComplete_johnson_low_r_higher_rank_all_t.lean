-- Prove2me | Theorems.hex_ad.hex_aa.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_johnson_low_r_higher_rank_all_t
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnson_low_r_higher_rank_all_t
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:15:37.227677+00:00
-- url     : https://prove2.me/theorems/adaa6b2e-a1dc-5a91-a0e5-689cc1714713
-- title:
--   Johnson low r higher rank all t: Theorem 17: Exact universal algebraic higher-rank feasibility for balanced Johnson `J(4p, 2p)`
-- statement:
--   Theorem 17: Exact universal algebraic higher-rank feasibility for balanced Johnson `J(4p, 2p)`
--       (even, `p = r + t`) and `J(4p+2, 2p+1)` (odd, `p = max(2, r-1) + t`) at ALL FOUR low ranks
--       `r = 3, 4, 5, 6` for ALL `t : Nat`, proving exact polynomial degree `2r + 1` and strict
--       positivity directly inside the Lean 4.36.0 kernel (zero interpolation).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnson_low_r_higher_rank_all_t` from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2615-L2692

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnson_low_r_higher_rank_all_t :
    ((johnsonEvenDiffPoly 3).length = 8 ∧ (johnsonEvenDiffPoly 4).length = 10 ∧
     (johnsonEvenDiffPoly 5).length = 12 ∧ (johnsonEvenDiffPoly 6).length = 14 ∧
     (johnsonOddDiffPoly 3 2).length = 8 ∧ (johnsonOddDiffPoly 4 3).length = 10 ∧
     (johnsonOddDiffPoly 5 4).length = 12 ∧ (johnsonOddDiffPoly 6 5).length = 14) ∧
    (∀ r ∈ ([3, 4, 5, 6] : List Nat), ∀ t : Nat,
      let pe := r + t
      let me := 2 * pe
      ((binomNat me r : Int) * (binomNat me r : Int) * (((pe : Int) + 1) * (4 * (pe : Int) - 1)) <
        ((binomNat (pe - 1) r : Int) * ((pe : Int) * (pe : Int)) +
         (binomNat pe r : Int) * (((pe : Int) + 1) * (3 * (pe : Int) - 1)) +
         (binomNat me r : Int) * (pe : Int)) * (binomNat (2 * me) r : Int)) ∧
      let po := (r - 1) + t
      let mo := 2 * po + 1
      (2 * ((binomNat mo r : Int) * (binomNat mo r : Int) * (((po : Int) + 1) * (4 * (po : Int) + 1))) <
        ((binomNat po r : Int) * ((2 * (po : Int) + 1) * (3 * (po : Int) + 1)) +
         (binomNat (po + 1) r : Int) * (((po : Int) + 1) * (2 * (po : Int) + 1)) +
         (binomNat mo r : Int) * (2 * (po : Int))) * (binomNat (2 * mo) r : Int))) := by sorry
