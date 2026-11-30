-- Prove2me | Theorems.hex_ac.hex_80.Thm_SYK_MajoranaSystem_listProduct_mul_generator
-- name    : SYK.MajoranaSystem.listProduct_mul_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:28.977937+00:00
-- url     : https://prove2.me/theorems/ac80d02a-1382-5c7d-8779-edb9411c4743
-- title:
--   Majorana System: list Product mul generator
-- statement:
--   Moving a generator past a product of distinct other generators contributes
--   one minus sign per factor.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L91-L97
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L91-L97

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

theorem SYK.MajoranaSystem.listProduct_mul_generator
    (i : Fin N) (l : List (Fin N)) (hi : i ∉ l) :
    (l.map M.ψ).prod * M.ψ i =
      ((-1 : ℂ) ^ l.length) • (M.ψ i * (l.map M.ψ).prod) := by sorry
