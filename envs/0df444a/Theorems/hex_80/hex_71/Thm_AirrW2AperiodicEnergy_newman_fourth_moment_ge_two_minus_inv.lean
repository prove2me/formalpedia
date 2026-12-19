-- Prove2me | Theorems.hex_80.hex_71.Thm_AirrW2AperiodicEnergy_newman_fourth_moment_ge_two_minus_inv
-- name    : AirrW2AperiodicEnergy.newman_fourth_moment_ge_two_minus_inv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:21:13.692425+00:00
-- url     : https://prove2.me/theorems/80713c81-4923-5717-b4bd-6771f0aa780c
-- title:
--   Newman Fourth-Moment Lower Bound $M_4(u) \ge w(2w - 1)$
-- statement:
--   Every $\{0,1\}$ Newman word of weight $w \ge 2$ satisfies $M_4(u) \ge w(2w - 1)$ (sharp on Golomb rulers).
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.newman_fourth_moment_ge_two_minus_inv {n : Nat} (u : Fin n → Int)
    (hu : IsNewmanWord u) (hw : 2 ≤ wordWeight u) :
    wordWeight u * (2 * wordWeight u - 1) ≤ fourthMoment u := by sorry
