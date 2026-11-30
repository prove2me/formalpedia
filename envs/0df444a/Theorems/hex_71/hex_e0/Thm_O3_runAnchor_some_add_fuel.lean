-- Prove2me | Theorems.hex_71.hex_e0.Thm_O3_runAnchor_some_add_fuel
-- name    : O3.runAnchor_some_add_fuel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:32.372254+00:00
-- url     : https://prove2.me/theorems/71e0da28-ff9f-400c-9711-0d0b4d8ffb62
-- title:
--   O3: run Anchor some add fuel
-- statement:
--   Once the deterministic loop has returned, additional unused fuel cannot
--   change its first accepted result.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L124-L143
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L124-L143

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
open O3
open Stage3Anchor

theorem O3.runAnchor_some_add_fuel {d : ℕ} (oracle : PairOracle d)
    (cfg : AnchorConfig d) {fuel start : ℕ} {history : OracleTrace d}
    {result : AnchorResult d}
    (hrun : runAnchor oracle cfg fuel start history = some result)
    (extra : ℕ) :
    runAnchor oracle cfg (fuel + extra) start history = some result := by sorry
