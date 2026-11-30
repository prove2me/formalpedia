-- Prove2me | Theorems.hex_ab.hex_31.Thm_Lax689794Proofs_Chars_mergeReal_spec
-- name    : Lax689794Proofs.Chars.mergeReal_spec
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:03:24.180165+00:00
-- url     : https://prove2.me/theorems/ab318ab9-e36f-533b-b2d5-a0fed4b7b818
-- title:
--   Realizing a join of two tree-decomposition characteristics
-- statement:
--   At a valid join node, suppose each child comes with a width-$k$ partial tree decomposition. For every characteristic $c$ listed by the join operation on the two child characteristics at capacity $k+1$, reconstruction succeeds. It returns a width-$k$ partial decomposition of the join and its characteristic is at least as good as $c$ in the run-wise order.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Chars/MergeFinal.lean#L602

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
open Lax689794Proofs Lax689794Proofs.Chars
open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem Lax689794Proofs.Chars.mergeReal_spec {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {c : CT}
    (hc : c ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)) :
    ∃ t, mergeReal a.bag ta tb c = some t ∧ PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by sorry
