-- Prove2me | Theorems.hex_64.hex_9b.Thm_Airr_9EWV0P_Width3TowardsThird_thm42_farkas_comb_soundness
-- name    : Airr_9EWV0P.Width3TowardsThird.thm42_farkas_comb_soundness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:26:18.609725+00:00
-- url     : https://prove2.me/theorems/649baffe-3cda-5ae5-87ef-3dc94c13025b
-- title:
--   Thm42 farkas comb soundness: Theorem 42 (Farkas-Bernstein Positivstellensatz Soundness):
-- statement:
--   Theorem 42 (Farkas-Bernstein Positivstellensatz Soundness):
--       If every valid poset satisfies P_i <= 0 and weights c_i >= 0,
--       then sum c_i * P_i <= 0, so certifying sum c_i * P_i > 0 proves infeasibility!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm42_farkas_comb_soundness` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L739-L762

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm42_farkas_comb_soundness : ∀ (cs ps : List Int),
    (∀ c ∈ cs, 0 ≤ c) →
    (∀ p ∈ ps, p ≤ 0) →
    (List.zipWith (· * ·) cs ps).foldl (· + ·) 0 ≤ 0 := by sorry
