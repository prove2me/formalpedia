-- Prove2me | Theorems.hex_68.hex_2a.Thm_Helfgott_ramareMoebius_of_plattGRH_book5
-- name    : Helfgott.ramareMoebius_of_plattGRH_book5
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T10:00:53.550382+00:00
-- url     : https://prove2.me/theorems/682a102f-7dcb-55eb-b674-941050ce7b7f
-- title:
--   Helfgott.ramareMoebius_of_plattGRH_book5
-- statement:
--   Helfgott's `mobius003` computation (Garald1/RSBounds): the Platt-GRH verification implies Ramare's bound $|\sum_{n\le x}\mu(n)/n|\le 0.03/\log x$ for all $x\ge 11815$.

import Mathlib
import Definitions.hex_21.hex_39.Def_TGRZ_TG19_TypeI1First

open Finset Real

namespace Helfgott

/-- Helfgott's `mobius003`: `PlattGRH` implies `RamareMoebius`. -/
theorem ramareMoebius_of_plattGRH_book5 (h : TernaryGoldbach.PlattGRH) :
    TernaryGoldbach.RamareMoebius := by sorry

end Helfgott
