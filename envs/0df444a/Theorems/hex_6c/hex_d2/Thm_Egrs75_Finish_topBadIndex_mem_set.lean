-- Prove2me | Theorems.hex_6c.hex_d2.Thm_Egrs75_Finish_topBadIndex_mem_set
-- name    : Egrs75.Finish.topBadIndex_mem_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:29:23.263801+00:00
-- url     : https://prove2.me/theorems/6cd21d09-ff01-4ea4-ad9b-bf1f89baed67
-- title:
--   Finish: top Bad Index mem set
-- statement:
--   The top bad index lies in `badIndexSet` (KERNEL-CLEAN; restated via membership).
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Egrs75/BadPrefixRoute.lean#L165-L167
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Egrs75/BadPrefixRoute.lean#L165-L167

module
public import Definitions.hex_7d.hex_90.Def_LeanPool_Egrs75_DigitVector
public import Definitions.hex_0a.hex_76.Def_LeanPool_Egrs75_DigitAtToolkit
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Definitions.hex_8b.hex_22.Def_LeanPool_Egrs75_ClearingHigh
public import Definitions.hex_2d.hex_d9.Def_LeanPool_Egrs75_MuFinish
public import Definitions.hex_12.hex_63.Def_LeanPool_Egrs75_Reduction
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_c7.hex_bf.Def_LeanPool_Egrs75_BadPrefixRoute
set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.Finish
open Nat
open Finset
open Egrs75
open Egrs75.LeafInduction
open Egrs75.RepairDV
open Egrs75.RepairPaperfaithful
open Egrs75.Probe

theorem Egrs75.Finish.topBadIndex_mem_set {q n : ℕ} (hq : 1 < q) (hbad : 0 < badCountQ q n) :
    topBadIndex q n ∈ badIndexSet q n := by sorry
