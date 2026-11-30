-- Prove2me | Theorems.hex_63.hex_65.Thm_Lax689794Proofs_Fun_E5D_mergeChain_runs
-- name    : Lax689794Proofs.Fun.E5D.mergeChain_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:04:18.613056+00:00
-- url     : https://prove2.me/theorems/6365a9b0-cf95-5f20-9f91-db2597a79ada
-- title:
--   Linear-in-path execution of reconstruction-chain merging
-- statement:
--   Let the two child chains have encoded sizes at most $s$, and let $B>1000+100(s+1)$ in a function table extending the merging program. Given a lattice path of length $\ell$ and an optional preceding index pair, the routine returns the encoded functional merge of the two chains. It takes at most $$250(s+3)\ell+8$$ functional-machine steps.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E5Inst.lean#L3449

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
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
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E5D
open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1
variable {Δ' : ℕ → Option Tm} (hΔ : Lax689794Proofs.Fun.E5D.Δ ⊑ Δ') (B : ℕ)
include hΔ

theorem Lax689794Proofs.Fun.E5D.mergeChain_runs (s : ℕ) (hB : 1000 + 100 * (s + 1) < B) (na nb : List CNode) (hna : sz na ≤ s)
    (hnb : sz nb ≤ s) : ∀ (path : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    Runs Δ' B fMergeChain [toVal na, toVal nb, toVal prev, toVal path] (toVal (mergeChain na nb prev path))
      (250 * (s + 3) * path.length + 8) := by sorry
