-- Prove2me | Theorems.hex_ab.hex_da.Thm_BooleanIsoperimetry_familyUp_compls
-- name    : BooleanIsoperimetry.familyUp_compls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:16:51.066618+00:00
-- url     : https://prove2.me/theorems/abda9e29-ae45-45e2-a1d0-3d4372fb6ea8
-- title:
--   Boolean Isoperimetry: family Up compls
-- statement:
--   **The `𝒰`-move commutes with vertex complementation at family level.**  For
--   disjoint blocks, `(familyUp U V A)ᶜˢ = familyUp V U (Aᶜˢ)`.  This is what reduces
--   upper-shadow control of a block move to lower-shadow control of the dual block
--   move on the complemented family.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Compression.lean#L885-L892
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/Compression.lean#L885-L892

module
public import Definitions.hex_1e.hex_18.Def_LeanPool_BooleanIsoperimetry_SimplicialCompression
public import Definitions.hex_76.hex_50.Def_LeanPool_BooleanIsoperimetry_LayerWindows
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_81.hex_94.Def_LeanPool_BooleanIsoperimetry_Compression
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open scoped FinsetFamily
open Finset
open BooleanIsoperimetry

theorem BooleanIsoperimetry.familyUp_compls {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (A : Finset (Cube N)) :
    (familyUp U V A)ᶜˢ = familyUp V U (Aᶜˢ) := by sorry
