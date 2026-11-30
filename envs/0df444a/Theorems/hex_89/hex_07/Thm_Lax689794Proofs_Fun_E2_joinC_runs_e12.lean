-- Prove2me | Theorems.hex_89.hex_07.Thm_Lax689794Proofs_Fun_E2_joinC_runs_e12
-- name    : Lax689794Proofs.Fun.E2.joinC_runs_e12
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:35.823058+00:00
-- url     : https://prove2.me/theorems/89070b0a-3cf1-5e47-8100-4d936bde707a
-- title:
--   Execution bound for joining two bounded characteristics
-- statement:
--   Let $a,b$ be well-formed over a bag $S$, with entries at most $K$ and encoded sizes at most $s$. In the stated extensions of the program tables and under the given value bound, the join routine produces the encoding of the functional list of join characteristics. Its number of functional-machine steps is at most $$14000(s+1)\,2^{48(|S|+K+2)^3}.$$
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E2.lean#L1928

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
variable {Δ' : ℕ → Option Tm} (hΔ : e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') (B : ℕ)
include hΔ hE1

theorem Lax689794Proofs.Fun.E2.joinC_runs_e12 {B0 : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : a.Wf B0 kmax) (hb : b.Wf B0 kmax) (s : ℕ)
    (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hB : 28000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + 2000 * (s + 1) + 2000 + R0k kmax + 1000 < B) :
    Runs Δ' B fJoinC [toVal kmax, toVal a, toVal b] (toVal (joinC kmax a b))
      (14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3)) := by sorry
