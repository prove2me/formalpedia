-- Prove2me | Theorems.hex_48.hex_e7.Thm_Lax689794Proofs_Fun_E5C3_applyRun_runs
-- name    : Lax689794Proofs.Fun.E5C3.applyRun_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:21.38206+00:00
-- url     : https://prove2.me/theorems/48e73c5f-46a8-435c-85fb-5d4f4dd304b4
-- title:
--   Executing an introduce plan along a reconstruction path
-- statement:
--   Let $p$ be an introduce plan and $r$ an annotated reconstruction tree, both of encoded size at most $s$. For a function table extending the program and $3000+400(8s+16)<B$, applying $p$ at a path of length $\ell$ returns the encoded functional answer. The step bound is $$\ell(20s+60)+c_{AA}(s,p)+40.$$
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E5Inst.lean#L2612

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
set_option maxRecDepth 100000
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E5C3
open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2
variable {Δ' : ℕ → Option Tm} (hΔ : Lax689794Proofs.Fun.E5C3.Δ ⊑ Δ') (B : ℕ)
include hΔ

theorem Lax689794Proofs.Fun.E5C3.applyRun_runs (s : ℕ) (hB : 3000 + 400 * (8 * s + 16) < B) (v : ℕ) (p : CT.Plan) (hp : sz p ≤ s) :
    ∀ (path : List ℕ) (r : AR), sz r ≤ s →
    Runs Δ' B fApplyRun [toVal v, toVal p, toVal path, toVal r] (toVal (applyRun v p path r))
      (path.length * (20 * s + 60) + cAA s p + 40) := by sorry
