-- Prove2me | Theorems.hex_4d.hex_6f.Thm_SYK_MajoranaSystem_psiProduct_mul_generator_of_mem
-- name    : SYK.MajoranaSystem.psiProduct_mul_generator_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:33.88508+00:00
-- url     : https://prove2.me/theorems/4d6f47a8-8495-5a9e-beb3-92ffb5f13a1c
-- title:
--   Majorana System: psi Product mul generator of mem
-- statement:
--   Moving an included generator past an interaction word contributes `q-1`
--   minus signs, because its own factor commutes with itself.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L271-L287
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L271-L287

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

theorem SYK.MajoranaSystem.psiProduct_mul_generator_of_mem
    (s : InteractionIndex N q) (i : Fin N) (hi : i ∈ s.1) :
    M.psiProduct s * M.ψ i =
      ((-1 : ℂ) ^ (q - 1)) • (M.ψ i * M.psiProduct s) := by sorry
