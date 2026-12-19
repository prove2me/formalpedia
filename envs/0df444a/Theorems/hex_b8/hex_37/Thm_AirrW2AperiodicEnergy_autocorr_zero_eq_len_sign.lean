-- Prove2me | Theorems.hex_b8.hex_37.Thm_AirrW2AperiodicEnergy_autocorr_zero_eq_len_sign
-- name    : AirrW2AperiodicEnergy.autocorr_zero_eq_len_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:20:57.743998+00:00
-- url     : https://prove2.me/theorems/b837e194-9c45-5b9b-95ef-541e867cea4b
-- title:
--   Zero-Lag Autocorrelation $C_0(w) = n$ for Sign Words
-- statement:
--   For every $\{\pm 1\}$-word $w$ of length $n$, the zero-lag autocorrelation equals $n$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.autocorr_zero_eq_len_sign {n : Nat} (w : Fin n → Int) (hw : IsSignWord w) :
    autocorr w 0 = (n : Int) := by sorry
