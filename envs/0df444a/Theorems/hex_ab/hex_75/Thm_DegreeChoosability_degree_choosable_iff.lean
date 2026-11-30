-- Prove2me | Theorems.hex_ab.hex_75.Thm_DegreeChoosability_degree_choosable_iff
-- name    : DegreeChoosability.degree_choosable_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:19:53.357726+00:00
-- url     : https://prove2.me/theorems/ab75c7c4-96a8-5ad4-9d52-6c17c07a543a
-- title:
--   Degree Choosability: degree choosable iff
-- statement:
--   **Erdős–Rubin–Taylor (1979), Borodin (1977).** A finite connected graph is degree-choosable if
--   and only if some vertex set `S` with at least three vertices induces a 2-connected subgraph which
--   is neither complete nor an odd cycle (that is, the graph is not a Gallai tree).
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L105-L111
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L105-L111

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_9a.hex_f7.Thm_ErdosRubinTaylor_degree_choosable_iff

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]

theorem DegreeChoosability.degree_choosable_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by sorry
