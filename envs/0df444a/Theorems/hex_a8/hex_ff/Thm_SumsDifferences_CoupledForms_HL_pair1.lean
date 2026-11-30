-- Prove2me | Theorems.hex_a8.hex_ff.Thm_SumsDifferences_CoupledForms_HL_pair1
-- name    : SumsDifferences.CoupledForms.HL_pair1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:02.720617+00:00
-- url     : https://prove2.me/theorems/a8ff17cd-b55c-416d-a074-a84895b68488
-- title:
--   Coupled Forms: HL pair1
-- statement:
--   The coupled pair itself has entropy `log #Γ`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L347-L355
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L347-L355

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

theorem SumsDifferences.CoupledForms.HL_pair1 {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) :
    HL Γ [(1, 0, 0, 0), (0, 1, 0, 0)] = Real.log #Γ := by sorry
