-- Prove2me | Theorems.hex_d5.hex_9b.Thm_P06_TwoTreeBidirectionalIPS
-- name    : P06_TwoTreeBidirectionalIPS
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:19:39.742988+00:00
-- url     : https://prove2.me/theorems/d59b8b1f-ad7e-5be6-ba63-2f28498c77cf
-- title:
--   Bidirectional IPS identities for deterministic two-tree translation with shared DAG size and occurrence bounds
-- statement:
--   For all natural n, c, m, take c masked signed triples of variables in Fin n and any map from m generator slots to original Boolean or clause indices. Suppose a finite ordered GF(2) DAG computes a certificate P in n variables and m slots, with P(x,0)=0 and P(x,old generators)=1. Let A count active positions, D be the maximum allocated tree depth and dY the maximum total slot exponent in a monomial of P. The specified shared substitution produces a DAG computing Q with Q(z,0)=0 and Q(z,implication and cloned clause generators)=1. Its degree is at most deg(P)+dY·(ceil(log₂(2D+1))+2), and its actual node count is at most source.size+n+m·(96D+79). Every edge slot in Q is a grouped tree edge and every ordinary variable lies in its group's finite node list. The sum of node-list lengths plus two per group is at most 6(n+A); the sum of directed edge-cover lengths is at most 18(n+A). Active positions map injectively to vertices, and every vertex has at most three incident slots and active clause positions combined. Projecting Q onto the full original Boolean and clause slot set gives both original IPS identities with degree at most deg(Q). These are graph, DAG and polynomial bounds, not time bounds or a reverse DAG size claim.
-- source:
--   P06 two-tree reduction, PathCircuitBridge.lean: P06TwoTreeCircuit.executableCircuitTranslation_bidirectional_IPS.

import Definitions.hex_d0.hex_52.Def_P06_TwoTreeIPS

theorem P06_TwoTreeBidirectionalIPS : P06TwoTreeCircuit.BidirectionalIPS := by sorry
