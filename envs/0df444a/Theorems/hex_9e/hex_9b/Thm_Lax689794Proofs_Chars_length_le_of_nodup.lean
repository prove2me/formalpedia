-- Prove2me | Theorems.hex_9e.hex_9b.Thm_Lax689794Proofs_Chars_length_le_of_nodup
-- name    : Lax689794Proofs.Chars.length_le_of_nodup
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:34.744051+00:00
-- url     : https://prove2.me/theorems/9e9b085a-1dd4-5ad1-a898-6bbacf1334bf
-- title:
--   Counting distinct bounded characteristics on a bag
-- statement:
--   Let $A$ be a duplicate-free list of good characteristics on a fixed bag $B$. If each characteristic has maximum entry at most $K$ and at most $m$ runs, then $$|A|\le \operatorname{cbound}(|B|,K,m).$$ The bound controls the number of distinct entries in a characteristic table.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Size/Alph.lean#L67

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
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

theorem Lax689794Proofs.Chars.length_le_of_nodup {B : Finset ℕ} {kmax m : ℕ} {l : List CT} (hnd : l.Nodup)
    (h : ∀ c ∈ l, Good B c ∧ c.maxEntry ≤ kmax ∧ c.count ≤ m) : l.length ≤ cbound B.card kmax m := by sorry
