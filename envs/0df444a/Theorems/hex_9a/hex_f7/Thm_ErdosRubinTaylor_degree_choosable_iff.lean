-- Prove2me | Theorems.hex_9a.hex_f7.Thm_ErdosRubinTaylor_degree_choosable_iff
-- name    : ErdosRubinTaylor.degree_choosable_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:16:42.428967+00:00
-- url     : https://prove2.me/theorems/9af743b5-40d2-5696-8ec8-7b595563403a
-- title:
--   Erdos Rubin Taylor: degree choosable iff
-- statement:
--   **Erdős–Rubin–Taylor (1979), Borodin (1977).** A finite connected graph is degree-choosable if
--   and only if some vertex set `S` with at least three vertices induces a 2-connected subgraph which
--   is neither complete nor an odd cycle (that is, the graph is not a Gallai tree).
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L55-L69
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L55-L69

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} [Fintype V]

theorem ErdosRubinTaylor.degree_choosable_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by sorry
