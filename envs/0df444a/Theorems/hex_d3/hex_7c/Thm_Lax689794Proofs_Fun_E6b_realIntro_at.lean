-- Prove2me | Theorems.hex_d3.hex_7c.Thm_Lax689794Proofs_Fun_E6b_realIntro_at
-- name    : Lax689794Proofs.Fun.E6b.realIntro_at
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:27:50.806972+00:00
-- url     : https://prove2.me/theorems/d37c53d3-2706-5785-abe0-445f1dc6dcfb
-- title:
--   Bounded execution of introduce-node witness reconstruction
-- statement:
--   For a good introduce node, a valid partial decomposition of its child and a target in the parent table, the reconstruction program returns the encoding of the functional introduce-node reconstruction. Its number of functional-machine steps is at most $Z_c(M,k)^{p_{RI}}$ under the stated size and value bounds.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E6bRun.lean#L2539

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
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E6b
open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5R

theorem Lax689794Proofs.Fun.E6b.realIntro_at {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ) {adj : Adj} {k M v : ℕ} {c : NT}
    (hg : (NT.intro v c).Good adj) (hw : (NT.intro v c).toRT.Width (k + 1))
    {t0 : RT} (hpt : PTD adj c k t0) {target : CT} (htg : target ∈ tables adj k (NT.intro v c))
    (hsz : sz t0 ≤ (2 * k + 8) * (2 * k + 6) * c.size) (hcM : c.size ≤ M) (hvM : v ≤ M)
    (hbagM : ∀ u ∈ c.bag, u ≤ M) (hB : (Zc M k ^ pRI + 2) ^ 2 < B) :
    Runs Δ' B E5R.fRealIntro [Val.nat E3C.fIntroPlans, toVal (k + 1), toVal v, toVal (nbrs adj v c.bag),
      toVal c.bag, toVal t0, toVal target]
      (toVal (realIntro (k + 1) v (nbrs adj v c.bag) c.bag t0 target)) (Zc M k ^ pRI) := by sorry
