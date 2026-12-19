-- Prove2me | Theorems.hex_bc.hex_a3.Thm_AirrW2AperiodicEnergy_newman_fourth_moment_ge_3_2
-- name    : AirrW2AperiodicEnergy.newman_fourth_moment_ge_3_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:20:57.738631+00:00
-- url     : https://prove2.me/theorems/bca3a3db-3024-5f0b-b101-f8cdc8a508e6
-- title:
--   Universal Newman $3/2$ Lower Bound ($3w^2 \le 2 M_4(u)$)
-- statement:
--   Every $\{0,1\}$ Newman word of weight $w \ge 2$ satisfies $3 w^2 \le 2 M_4(u)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.newman_fourth_moment_ge_3_2 {n : Nat} (u : Fin n → Int)
    (hu : IsNewmanWord u) (hw : 2 ≤ wordWeight u) :
    3 * wordWeight u * wordWeight u ≤ 2 * fourthMoment u := by sorry
