-- Prove2me | Theorems.hex_d0.hex_63.Thm_Egrs75_MuFinish_egrs_crux_mu
-- name    : Egrs75.MuFinish.egrs_crux_mu
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:31:06.542536+00:00
-- url     : https://prove2.me/theorems/d0639a73-55f4-42b7-8c38-1572d5dda0f0
-- title:
--   Mu Finish: egrs crux mu
-- statement:
--   The crux itself, closed: `A_p ∩ A_q` is infinite.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Egrs75/MuFinish.lean#L452-L455
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Egrs75/MuFinish.lean#L452-L455

module
public import Definitions.hex_0a.hex_76.Def_LeanPool_Egrs75_DigitAtToolkit
public import Definitions.hex_e5.hex_a3.Def_LeanPool_Egrs75_ConditionThreeWindow
public import Definitions.hex_0e.hex_62.Def_LeanPool_Egrs75_AddBranch
public import Definitions.hex_4e.hex_d0.Def_LeanPool_Egrs75_MoveDigits
public import Definitions.hex_12.hex_63.Def_LeanPool_Egrs75_Reduction
public import Definitions.hex_b6.hex_4c.Def_LeanPool_Egrs75_RoundUp
public import Definitions.hex_ca.hex_31.Def_LeanPool_Egrs75_SeedWindow
public import Definitions.hex_9e.hex_8e.Def_LeanPool_Egrs75_SubtractBranch
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_2d.hex_d9.Def_LeanPool_Egrs75_MuFinish
set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.MuFinish
open Nat
open Egrs75
open Egrs75.LeafInduction
open Egrs75.RepairDV
open Egrs75.RepairPaperfaithful
open Egrs75.P4

theorem Egrs75.MuFinish.egrs_crux_mu {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q) :
    {n : ℕ | LowDigits p n ∧ LowDigits q n}.Infinite := by sorry
