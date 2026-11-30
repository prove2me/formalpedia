-- Prove2me | Theorems.hex_d9.hex_fc.Thm_SumsDifferences_CoupledForms_Det_gen
-- name    : SumsDifferences.CoupledForms.Det.gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:05.836473+00:00
-- url     : https://prove2.me/theorems/d9fc31ee-913f-4f8b-92e2-a502e17511a8
-- title:
--   Det: gen
-- statement:
--   **General determination witness**: `f = Σ mₖ lₖ + a X₁ + b Y₁ + c X₂ + e Y₂`, where
--   `X₁, Y₁` may be used only if `X₁ - Y₁` is an integer combination of `l`, and similarly for the
--   second pair.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L132-L161
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L132-L161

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

theorem SumsDifferences.CoupledForms.Det.gen {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l : List V4} {f : V4} (m m₁ m₂ : List ℤ) (a b c e : ℤ)
    (hf : f = lc m l + (a, b, c, e))
    (h₁ : (a = 0 ∧ b = 0) ∨ lc m₁ l = (1, -1, 0, 0))
    (h₂ : (c = 0 ∧ e = 0) ∨ lc m₂ l = (0, 0, 1, -1)) : Det Γ l f := by sorry
