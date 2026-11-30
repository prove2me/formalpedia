-- Prove2me | Theorems.hex_be.hex_ed.Thm_SumsDifferences_NonShannon_pushWeight_copy_ci
-- name    : SumsDifferences.NonShannon.pushWeight_copy_ci
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:34.444341+00:00
-- url     : https://prove2.me/theorems/beedc8e3-6ddf-59a3-8641-8c561f42e3d6
-- title:
--   Non Shannon: push Weight copy ci
-- statement:
--   The joint weight of the copy factorises.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L153-L177
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L153-L177

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]

theorem SumsDifferences.NonShannon.pushWeight_copy_ci {s : Finset ι} {p : ι → ℝ} (K : ι → κ) [DecidableEq α] [DecidableEq β]
    (F : ι → α) (G : ι → β) (f : α) (g : β) (k : κ) :
    pushWeight (copySet s K) (copyW s p K) (fun q => (F q.1, G q.2, K q.1)) (f, g, k)
      = pushWeight s p (fun i => (F i, K i)) (f, k) * pushWeight s p (fun i => (G i, K i)) (g, k)
          / pushWeight s p K k := by sorry
