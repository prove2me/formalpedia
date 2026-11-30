-- Prove2me | Theorems.hex_7d.hex_bf.Thm_DegreeChoosability_list_brooks
-- name    : DegreeChoosability.list_brooks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:19:42.459372+00:00
-- url     : https://prove2.me/theorems/7dbf6501-bb79-50fa-8aba-40fda3ee1ed7
-- title:
--   Degree Choosability: list brooks
-- statement:
--   **Brooks' theorem for lists (Vizing 1976; Erdős–Rubin–Taylor 1979).** A finite connected graph
--   that is neither complete nor an odd cycle can be properly coloured from any lists of at least
--   `Δ(G)` colours.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L126-L130
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L126-L130

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_16.hex_39.Thm_ErdosRubinTaylor_list_brooks

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]

theorem DegreeChoosability.list_brooks {Color : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n))
    (L : V → Finset Color) (hL : ∀ v, G.maxDegree ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by sorry
