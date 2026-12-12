-- Prove2me | Theorems.hex_c0.hex_55.Thm_P06NAEBidirectionalDegree
-- name    : P06NAEBidirectionalDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:26:03.434278+00:00
-- url     : https://prove2.me/theorems/c055aa60-b691-5fd6-9fb6-5b2673b85473
-- title:
--   Bidirectional ordinary IPS translation for ternary NAE with explicit degree and shared-gate bounds
-- statement:
--   For any indexed family of $n$ unsigned ternary NAE constraints, write $P=xyz$, $Q=(1+x)(1+y)(1+z)$ and $T=P+Q$. Keep every Boolean generator. An ordinary IPS refutation using the paired slots with total source degree at most $d$ and at most $s$ shared arithmetic gates transfers to the compressed slots with degree at most $2d$ and at most $s+6n$ gates. Conversely a compressed refutation of the same initial bounds transfers to the paired system with degree at most $d$ and at most $s+n$ gates. The statement allows nonlinear certificates and repeated indices.
-- source:
--   Ordinary ternary NAE certificate bridge, 11 December 2026. Gate inventory and semantic degree formulation.

import Definitions.hex_de.hex_be.Def_P06NAETransfer

theorem P06NAEBidirectionalDegree : ∀ (V : Type) (n : Nat) (E : TripleNAE.Triples V n) (d s : Nat),
    (∀ p, TripleNAE.Original E p d s → TripleNAE.Reduced E (TripleNAE.subst (TripleNAE.forward E) p) (2*d) (s+6*n)) ∧
    (∀ p, TripleNAE.Reduced E p d s → TripleNAE.Original E (TripleNAE.subst TripleNAE.backward p) d (s+n)) := by sorry
