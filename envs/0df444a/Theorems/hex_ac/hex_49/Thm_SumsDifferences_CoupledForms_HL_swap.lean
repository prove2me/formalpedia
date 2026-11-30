-- Prove2me | Theorems.hex_ac.hex_49.Thm_SumsDifferences_CoupledForms_HL_swap
-- name    : SumsDifferences.CoupledForms.HL_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:29:31.688482+00:00
-- url     : https://prove2.me/theorems/ac494200-6c29-4821-92f9-9f5f05435025
-- title:
--   Coupled Forms: HL swap
-- statement:
--   The Coupled Forms construction uses the HL swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L218-L234
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L218-L234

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

theorem SumsDifferences.CoupledForms.HL_swap (Γ : Finset (G × G)) (l : List V4) : HL Γ (l.map sw4) = HL Γ l := by sorry
