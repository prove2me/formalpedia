-- Prove2me | Theorems.hex_8a.hex_3d.Thm_SumsDifferences_CoupledForms_HL_X1
-- name    : SumsDifferences.CoupledForms.HL_X1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:27:07.952612+00:00
-- url     : https://prove2.me/theorems/8a3d0ba2-2449-40fd-94d6-3c74fd2f7b25
-- title:
--   Coupled Forms: HL X1
-- statement:
--   The Coupled Forms construction uses the HL X1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L243-L248
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L243-L248

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HL_X1 {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : HL Γ [(1, 0, 0, 0)] = ent (margFst Γ) := by sorry
