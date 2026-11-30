-- Prove2me | Theorems.hex_cb.hex_6b.Thm_ErdosRubinTaylor_gallai_univ_of_not
-- name    : ErdosRubinTaylor.gallai_univ_of_not
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:16:39.006842+00:00
-- url     : https://prove2.me/theorems/cb6b99e4-bb62-5dbb-b1c8-284f0251429f
-- title:
--   Erdos Rubin Taylor: gallai univ of not
-- statement:
--   If no vertex set witnesses that `G` is not a Gallai tree, then `G` is a Gallai set.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L40-L50
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L40-L50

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
omit [Fintype V]

theorem ErdosRubinTaylor.gallai_univ_of_not (G : SimpleGraph V)
    (h : ¬ ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n)) : Gallai G Set.univ := by sorry
