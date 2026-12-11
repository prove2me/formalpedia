-- Prove2me | Theorems.hex_c4.hex_bc.Thm_Airr_9EWV0P_Width3TowardsThird_thm25_f2_concave_endpoint_pos
-- name    : Airr_9EWV0P.Width3TowardsThird.thm25_f2_concave_endpoint_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:23:51.147161+00:00
-- url     : https://prove2.me/theorems/c4bc6817-e331-5551-83c2-722ce1d7b900
-- title:
--   Thm25 f2 concave endpoint pos: Theorem 25 (Exact Concave Endpoint Principle for f_2(B), ZERO Calculus!):
-- statement:
--   Theorem 25 (Exact Concave Endpoint Principle for f_2(B), ZERO Calculus!):
--       Let F2(B) = c0 + 3*M*B + 5*B*(S - B) (with coeff of B^2 equal to -5 < 0).
--       For ANY B in [B1, B2], if F2(B1) > 0 and F2(B2) > 0, then F2(B) > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm25_f2_concave_endpoint_pos` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L411-L499

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm25_f2_concave_endpoint_pos (c0 M S B1 B2 B : Int)
    (h1 : B1 ≤ B) (h2 : B ≤ B2)
    (hF1 : 0 < c0 + 3 * M * B1 + 5 * B1 * (S - B1))
    (hF2 : 0 < c0 + 3 * M * B2 + 5 * B2 * (S - B2)) :
    0 < c0 + 3 * M * B + 5 * B * (S - B) := by sorry
