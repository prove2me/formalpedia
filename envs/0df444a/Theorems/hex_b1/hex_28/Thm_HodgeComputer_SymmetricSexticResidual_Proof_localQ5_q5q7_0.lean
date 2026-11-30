-- Prove2me | Theorems.hex_b1.hex_28.Thm_HodgeComputer_SymmetricSexticResidual_Proof_localQ5_q5q7_0
-- name    : HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_0
-- status  : Proved
-- author  : @benediamond
-- created : 2026-11-24T22:03:06.686933+00:00
-- url     : https://prove2.me/theorems/b128761b-c77f-4bcf-8b34-5a206074c615
-- title:
--   $Q_5/Q_7$ weight recurrence Kronecker slice 0 ($Q \in \{-24, \dots, -15\}$)
-- statement:
--   Verifies `checkQ5Q7Bounds = true` and `checkQ5Q7Chunk (-24) 10 = true`, certifying vanishing of all 13 recurrence polynomials in `q5q7RecList` at $(S, Q) = (2^{455}, q)$ for $q \in \{-24, \dots, -15\}$.
-- source:
--   https://github.com/hodge-computer/sextics/blob/79defa555452e16e3125da280ac2c0103a85a72d/data/symmetric-sextic-residual/LocalResidueQ5Alg.lean#L485-L490

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false

theorem HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_0 :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Bounds = true ∧ SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk (-24) 10 = true := by sorry
