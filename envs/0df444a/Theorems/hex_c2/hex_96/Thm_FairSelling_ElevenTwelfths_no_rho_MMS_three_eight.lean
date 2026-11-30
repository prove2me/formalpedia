-- Prove2me | Theorems.hex_c2.hex_96.Thm_FairSelling_ElevenTwelfths_no_rho_MMS_three_eight
-- name    : FairSelling.ElevenTwelfths.no_rho_MMS_three_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:16:04.904134+00:00
-- url     : https://prove2.me/theorems/c2966c95-431b-4cb2-83d5-be605e00fee3
-- title:
--   Eleven Twelfths: no rho MMS three eight
-- statement:
--   **Proposition 1 (the `11/12` gap for `n = 3`, `m = 8`).**  For every `ρ > 11/12` there
--   is an instance with three agents and eight goods, non-negative additive valuations and
--   non-negative prices, in which every valid outcome leaves some agent with strictly less than
--   `ρ` times her maximin share with selling.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ElevenTwelfths.lean#L195-L308
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ElevenTwelfths.lean#L195-L308

import Mathlib
import Definitions.hex_2c.hex_14.Def_RequestProject_ThreeAgents
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
import Definitions.hex_7b.hex_52.Def_RequestProject_ElevenTwelfths
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ElevenTwelfths
open FeigeNorkin

theorem FairSelling.ElevenTwelfths.no_rho_MMS_three_eight {ρ : ℝ} (hρ : 11/12 < ρ) :
    ∀ o : Outcome (Fin 8) 3, o.Valid (instP (min (ρ - 11/12) 1 / 12)) →
      ∃ i, util (instV i) o i
        < ρ * MMS 3 (instV i) (instP (min (ρ - 11/12) 1 / 12)) := by sorry
