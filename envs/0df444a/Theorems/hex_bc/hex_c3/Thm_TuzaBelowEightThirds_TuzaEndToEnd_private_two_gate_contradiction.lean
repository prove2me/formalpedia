-- Prove2me | Theorems.hex_bc.hex_c3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_contradiction
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_contradiction
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:00.508792+00:00
-- url     : https://prove2.me/theorems/bcc3d0b6-f0cc-534e-9ff2-c46c19652559
-- title:
--   Three-for-two source exchange refuting simultaneous one-gate and two-gate contacts
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $q, q' \in Q$ be two distinct sources on vertices $a, b, c, z, t, x \in V$ (satisfying the non-coincidence hypotheses $a, b, c$ distinct, $z \ne a, b, t$, $t \ne a$, and $x \notin \{a, b, c, z, t\}$) such that $\mathrm{sourceGates}(O, q) = \{az, bz\}$, $\mathrm{sourceBaseSet}(O, q') = \{ac\}$, and $\mathrm{sourceGates}(O, q') = \{at, ct\}$. Assume $zt$ and $zx$ are unoccupied red edges outside $E(A \cup P)$ and $ax, bx, cx \in E(O) \setminus E(A \cup P)$. Then the simultaneous occurrence of a two-gate check triangle $J_2 = \{a, z, t\}$, a one-gate wing check triangle $\{b, z, x\}$, and a free page $\{a, c, x\}$ of $q'$ is impossible:
--
--   $$
--   \neg\Bigl(\mathrm{IsCheckTri}(\mathrm{lt}, \{a, z, t\}) \;\wedge\; \mathrm{IsCheckTri}(\mathrm{lt}, \{b, z, x\}) \;\wedge\; \mathrm{IsFreePage}(\mathrm{lt}, q', \{a, c, x\})\Bigr).
--   $$
--
--   This explicit packing exchange supplies the contradiction core of Proposition B.2(3), establishing that no source can participate in both a one-gate contact and a two-gate contact.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_contradiction {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q q' J₂ : Finset V} {a b c z t x : V}
    (hqQ : q ∈ lt.Q) (hq'Q : q' ∈ lt.Q) (hqq' : q ≠ q')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haz : a ≠ z) (hbz : b ≠ z)
    (hat : a ≠ t) (hzt : z ≠ t)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxz : x ≠ z) (hxt : x ≠ t)
    (hq_gates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hq'_base : sourceBaseSet lt.O q' = {s(a, c)})
    (hq'_gates : sourceGates lt.O q' = {s(a, t), s(c, t)})
    (hJ2 : IsCheckTri lt J₂) (hJ2_eq : J₂ = {a, z, t})
    (hred_zt : isRed lt.O s(z, t)) (hzt_unocc : s(z, t) ∉ packEdges lt.K)
    (hchk_bzx : IsCheckTri lt {b, z, x})
    (hred_zx : isRed lt.O s(z, x)) (hzx_unocc : s(z, x) ∉ packEdges lt.K)
    (hFp' : IsFreePage lt q' {a, c, x})
    (hax_f : s(a, x) ∈ packEdges lt.O \ packEdges lt.K)
    (hbx_f : s(b, x) ∈ packEdges lt.O \ packEdges lt.K)
    (hcx_f : s(c, x) ∈ packEdges lt.O \ packEdges lt.K) : False := by sorry
