-- Prove2me | Theorems.hex_d1.hex_04.Thm_SYK_MajoranaSystem_anticommute
-- name    : SYK.MajoranaSystem.anticommute
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:58.014942+00:00
-- url     : https://prove2.me/theorems/d104feec-2bb5-5574-bc11-03229f7eab2c
-- title:
--   Majorana System: anticommute
-- statement:
--   The Majorana System construction uses the anticommute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L52-L56
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean#L52-L56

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

theorem SYK.MajoranaSystem.anticommute {i j : Fin N} (hij : i ≠ j) :
    M.ψ i * M.ψ j = -(M.ψ j * M.ψ i) := by sorry
