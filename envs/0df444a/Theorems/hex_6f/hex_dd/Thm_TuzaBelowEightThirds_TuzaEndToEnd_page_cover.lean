-- Prove2me | Theorems.hex_6f.hex_dd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_cover
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.page_cover
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:14.088222+00:00
-- url     : https://prove2.me/theorems/6fddd500-7336-52e5-a662-93cd1bf75297
-- title:
--   Page triangle cover bound in terms of singleton groups, repeated sources, private sources, and hinges
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with triangle covering number $\tau(G)$ and lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, singleton-group sources $Q_L = Q_L(\mathrm{lt})$, repeated sources $Q_{\ge 2} = \mathrm{repeatedSources}(\mathrm{lt})$, private singleton sources $Q_L^{\mathrm{priv}} = \mathrm{Q\_L\_priv}(\mathrm{lt})$, and private hinge set $H_L = H_L(\mathrm{lt})$. Then
--
--   $$
--   \tau(G) + |Q_L| + |Q_{\ge 2}| + |Q_L^{\mathrm{priv}}| \le 3\bigl(|A| + |P|\bigr) + |H_L|.
--   $$
--
--   This establishes the second inequality of Proposition B.3 ($\tau(G) + \lambda + h + b \le 3\ell + j$), supplying the crucial negative coefficients on $\lambda$, $h$, and $b$ in the global dual elimination.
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
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.page_cover {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + (Q_L lt).card + (repeatedSources lt).card + (Q_L_priv lt).card ≤
      3 * (lt.A.card + lt.P.card) + (H_L lt).card := by sorry
