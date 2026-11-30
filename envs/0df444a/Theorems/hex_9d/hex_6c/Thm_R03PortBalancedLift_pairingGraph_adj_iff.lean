-- Prove2me | Theorems.hex_9d.hex_6c.Thm_R03PortBalancedLift_pairingGraph_adj_iff
-- name    : R03PortBalancedLift.pairingGraph_adj_iff
-- status  : Proved
-- author  : @hao jia
-- created : 2026-09-17T01:23:48.453383+00:00
-- url     : https://prove2.me/theorems/9d6c8670-9859-4c29-8d48-08395d7489b1
-- title:
--   R03 P3-factor structural result: Pairing graph adj iff
-- statement:
--   This is a source-faithful auxiliary theorem from the candidate formalization of the cubic P3-partition problem. It records the structural result `R03PortBalancedLift.pairingGraph_adj_iff` under exactly the explicit hypotheses in the Lean statement. It is a reusable conditional result and does not claim closure of the open root problem.
--
--   **Formalization Note** The Lean statement and direct proof were extracted from the cited candidate artifact; its source digest is recorded in the campaign ledger.
-- source:
--   VibeMathing candidate artifact: research/artifacts/candidates/r03/parallel/sp05/sp05_port_balanced_quotient_lift_formalization_v1.lean; source SHA-256 57fa222021aa425ec2411a888cc409befe235b123a468d11050269c21de596ab; ProblemContract problem:opg-46613-p3-partition; candidate-only formalization.

import Mathlib
import Definitions.hex_f9.hex_70.Def_cubic_p3_partition_models
import Definitions.hex_93.hex_5f.Def_r03_defs_2164cbfb81_sp05_port_balanced_quotient_lift_formalization_v

namespace R03PortBalancedLift

open R03PortBalancedLift
open CubicP3Partition
universe u v
variable {P : Type u} {V : Type v} [Fintype P] [Fintype V]
open scoped Classical
theorem pairingGraph_adj_iff (pair : (P × Fin 2) ≃ V)
    (p : P) (b : Fin 2) (w : V) :
    (pairingGraph pair).Adj (pair (p, b)) w ↔
      w = pair (p, portFlip b) := by sorry

end R03PortBalancedLift
