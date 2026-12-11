-- Prove2me | Theorems.hex_a9.hex_1f.Thm_Airr_9EWV0P_Width3TowardsThird_thm23_simplex_param_exact
-- name    : Airr_9EWV0P.Width3TowardsThird.thm23_simplex_param_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:23:30.74716+00:00
-- url     : https://prove2.me/theorems/a91f89b3-e32c-5680-ae3a-b65727904782
-- title:
--   Thm23 simplex param exact: Theorem 23 (Exact Division-Free Simplex Parametrization of (alpha, g1, beta)):
-- statement:
--   Theorem 23 (Exact Division-Free Simplex Parametrization of (alpha, g1, beta)):
--       Setting al = y*(x + sal*y), g1 = y*(z + sg*(1-sal)*y), beta = (1-sal)*(1-sg)*y^2
--       with x+y+z = S (in scaled ints where S = 1) gives al + g1 + beta = y identically,
--       and t_hi = al*(al+g1)/y = (x + sal*y)*(al+g1) with ZERO division by y!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm23_simplex_param_exact` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L361-L387

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm23_simplex_param_exact (x y z sal sg : Int)
    (hsum : x + y + z = 1) :
    y * (x + sal * y) + y * (z + sg * (1 - sal) * y) + (1 - sal) * (1 - sg) * (y * y) = y := by sorry
