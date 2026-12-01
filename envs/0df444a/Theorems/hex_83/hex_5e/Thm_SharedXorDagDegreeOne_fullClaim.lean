-- Prove2me | Theorems.hex_83.hex_5e.Thm_SharedXorDagDegreeOne_fullClaim
-- name    : SharedXorDagDegreeOne.fullClaim
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:08:18.552451+00:00
-- url     : https://prove2.me/theorems/835e1547-90ac-5dd7-bad7-b23feb833818
-- title:
--   Linear degree-one IPS certificates for shared XOR DAGs
-- statement:
--   For every finite acyclic network of two-input XOR gates with shared wires and affine output constraints, every input assignment has a unique gate-by-gate extension. If the combined gate/output affine system is inconsistent, the canonical CNF containing exactly one clause for each falsifying assignment to each residual has a degree-one IPS refutation of arithmetic circuit size at most twice its clause count plus one. Shared wires remain single variables; the network is not unfolded into a tree.
-- source:
--   Research candidate event P06:359, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_55.hex_ae.Def_T69P06SharedXor

theorem SharedXorDagDegreeOne.fullClaim : SharedXorDagDegreeOne.FullClaim := by sorry
