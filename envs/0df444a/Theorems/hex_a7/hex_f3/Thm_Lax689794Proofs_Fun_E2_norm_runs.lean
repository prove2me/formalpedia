-- Prove2me | Theorems.hex_a7.hex_f3.Thm_Lax689794Proofs_Fun_E2_norm_runs
-- name    : Lax689794Proofs.Fun.E2.norm_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:35.14425+00:00
-- url     : https://prove2.me/theorems/a7f3497e-2f64-5f82-8139-aa1f479d7910
-- title:
--   Polynomial execution bound for normalizing a characteristic
-- statement:
--   Let $c$ be a characteristic of encoded size at most $s$. In a function table extending the characteristic and sequence routines, suppose $14000(s+1)^5<B$. The normalization program returns the encoding of the normalized characteristic within $$6200(s+1)^5$$ functional-machine steps.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E2.lean#L875

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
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
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E2
open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq
variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (hE : E1A.Δ ⊑ Δ') (B : ℕ)
include hΔ
include hE

theorem Lax689794Proofs.Fun.E2.norm_runs (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 14000 * (s + 1) ^ 5 < B) :
    Runs Δ' B fNorm [toVal c] (toVal (norm c)) (6200 * (s + 1) ^ 5) := by sorry
