-- Prove2me | Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
-- name    : SYK.length_orderedIndices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:36.608919+00:00
-- url     : https://prove2.me/theorems/cf277367-3d90-5b29-8840-af6b6216be8b
-- title:
--   SYK: length ordered Indices
-- statement:
--   The SYK construction uses the length ordered Indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Definitions.lean#L45-L47
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Definitions.lean#L45-L47

module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
set_option autoImplicit true
@[expose] public section
public section
open SYK

theorem SYK.length_orderedIndices {N q : ℕ} (s : InteractionIndex N q) :
    (orderedIndices s).length = q := by sorry
