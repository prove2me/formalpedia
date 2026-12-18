-- Prove2me | Theorems.hex_83.hex_22.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_private_hinge
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_private_hinge
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:50.46024+00:00
-- url     : https://prove2.me/theorems/83227a5e-82be-556c-a398-b60285757c8d
-- title:
--   Exact Weight 3 for the Private-Source Hinge Selection Rule
-- statement:
--   Let $V$ be a finite vertex type with decidable equality, let $e \in \mathrm{Sym}^2(V)$ be any target edge (in applications, the unoccupied red hinge $zx$), and let $z, x, a, b \in V$ be four pairwise distinct vertices. The rule selecting $e$ whenever $zx$ is noncrossing and at least one of $az, bz$ crosses has exact scaled firing count
--
--   $$8 \cdot \mathrm{ruleCount}\bigl(\langle e, c \mapsto (\neg\mathrm{isCross}(c, zx)) \wedge (\mathrm{isCross}(c, az) \vee \mathrm{isCross}(c, bz))\rangle\bigr) = 3 \cdot 2^{|V|}.$$
--
--   This exact weight prices the private-source hinge rule covering both one-gate check triangles $azx$ and $bzx$ of a private single source $abz$ (with unique free page $abx$) at weight $3$, achieving the $\omega + 2$ bound when hinge multiplicity is $\omega = 1$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 (Proposition 3.5) / TuzaCore.lean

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_private_hinge {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) {z x a b : V}
    (hzx : z ≠ x) (hza : z ≠ a) (hzb : z ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    8 * ruleCount ⟨e, fun c => (!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))⟩ =
      3 * 2 ^ Fintype.card V := by sorry
