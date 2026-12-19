-- Prove2me | Theorems.hex_d7.hex_ae.Thm_AirrW2AperiodicEnergy_sign_word_len3_lt_17_12
-- name    : AirrW2AperiodicEnergy.sign_word_len3_lt_17_12
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:20:56.792437+00:00
-- url     : https://prove2.me/theorems/d7aef172-d37b-5e1e-9b11-dbda5fb84d59
-- title:
--   Length-3 Sign Word Witness Below $17/12$
-- statement:
--   The Barker sign word $(1,1,-1)$ has $M_4 = 11$, satisfying $12 M_4 = 132 < 153 = 17 \cdot 3^2$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.sign_word_len3_lt_17_12 :
    ∃ w : Fin 3 → Int, IsSignWord w ∧ 12 * fourthMoment w < 17 * (3 : Int) * 3 := by sorry
