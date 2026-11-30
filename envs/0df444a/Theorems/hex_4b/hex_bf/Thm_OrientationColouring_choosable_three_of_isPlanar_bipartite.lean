-- Prove2me | Theorems.hex_4b.hex_bf.Thm_OrientationColouring_choosable_three_of_isPlanar_bipartite
-- name    : OrientationColouring.choosable_three_of_isPlanar_bipartite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:59:02.077133+00:00
-- url     : https://prove2.me/theorems/4bbf7004-4864-5ef6-8eb7-ac4789610a73
-- title:
--   Orientation Colouring: choosable three of is Planar bipartite
-- statement:
--   **Alon–Tarsi (1992).** Every finite planar bipartite graph is 3-choosable.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/Solution.lean#L47-L51
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/Solution.lean#L47-L51

module
public import Mathlib
public import Definitions.hex_0c.hex_4a.Def_AlonTarsiLib_AlonTarsi
public import Definitions.hex_02.hex_7a.Def_AlonTarsiChoosability_Solution
public import Theorems.hex_43.hex_11.Thm_AlonTarsi_choosable_three_of_isPlanar_bipartite

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open OrientationColouring
open AlonTarsi
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V]

theorem OrientationColouring.choosable_three_of_isPlanar_bipartite [Finite V] {Color : Type*} (G : SimpleGraph V)
    (hP : LeanPool.K5MinorFreeChoosability.IsPlanar G) (hB : G.Colorable 2)
    (L : V → Finset Color) (hL : ∀ v, 3 ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by sorry
