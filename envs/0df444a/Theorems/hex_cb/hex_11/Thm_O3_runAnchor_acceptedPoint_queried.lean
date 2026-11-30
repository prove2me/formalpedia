-- Prove2me | Theorems.hex_cb.hex_11.Thm_O3_runAnchor_acceptedPoint_queried
-- name    : O3.runAnchor_acceptedPoint_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:04.655095+00:00
-- url     : https://prove2.me/theorems/cb1112a0-2300-4d7a-84ca-8a3afdbfac9c
-- title:
--   O3: run Anchor accepted Point queried
-- statement:
--   The accepted probe is the last observation of every successful proof-level
--   anchor execution.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L343-L366
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L343-L366

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.runAnchor_acceptedPoint_queried (oracle : PairOracle d)
    (cfg : AnchorConfig d) :
    ∀ {fuel epoch : ℕ} {history : OracleTrace d} {ar : AnchorResult d},
      runAnchor oracle cfg fuel epoch history = some ar →
      WasQueried ar.observations ar.acceptedPoint := by sorry
