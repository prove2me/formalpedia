-- Prove2me | Theorems.hex_b3.hex_f8.Thm_SYK_MajoranaSystem_listProduct_eq_sign_smul_of_perm
-- name    : SYK.MajoranaSystem.listProduct_eq_sign_smul_of_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:33.636878+00:00
-- url     : https://prove2.me/theorems/b3f881d3-b8f7-5cc3-b979-a4358badd400
-- title:
--   Majorana System: list Product eq sign smul of perm
-- statement:
--   Reordering a word of Majorana generators changes it by a sign.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L205-L235
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L205-L235

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)

theorem SYK.MajoranaSystem.listProduct_eq_sign_smul_of_perm
    (l₁ l₂ : List (Fin N)) (h : l₁.Perm l₂) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      (l₁.map M.ψ).prod = c • (l₂.map M.ψ).prod := by sorry
