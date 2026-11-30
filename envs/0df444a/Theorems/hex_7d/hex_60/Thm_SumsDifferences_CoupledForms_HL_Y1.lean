-- Prove2me | Theorems.hex_7d.hex_60.Thm_SumsDifferences_CoupledForms_HL_Y1
-- name    : SumsDifferences.CoupledForms.HL_Y1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:27:03.504556+00:00
-- url     : https://prove2.me/theorems/7d60b859-8c01-4ada-bed8-f83726230675
-- title:
--   Coupled Forms: HL Y1
-- statement:
--   The Coupled Forms construction uses the HL Y1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L250-L255
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L250-L255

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

theorem SumsDifferences.CoupledForms.HL_Y1 {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : HL Γ [(0, 1, 0, 0)] = ent (margSnd Γ) := by sorry
