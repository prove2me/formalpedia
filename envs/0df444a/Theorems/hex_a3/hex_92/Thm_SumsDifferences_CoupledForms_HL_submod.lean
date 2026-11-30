-- Prove2me | Theorems.hex_a3.hex_92.Thm_SumsDifferences_CoupledForms_HL_submod
-- name    : SumsDifferences.CoupledForms.HL_submod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:21:28.247111+00:00
-- url     : https://prove2.me/theorems/a392e399-56ea-41aa-aa39-f3d6162c6a06
-- title:
--   Coupled Forms: HL submod
-- statement:
--   **Submodularity** for lists of forms: `H(A, B, C) + H(B) ≤ H(A, B) + H(B, C)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L198-L203
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L198-L203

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

theorem SumsDifferences.CoupledForms.HL_submod {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) (l₁ l₂ l₃ : List V4) :
    HL Γ (l₁ ++ l₂ ++ l₃) + HL Γ l₂ ≤ HL Γ (l₁ ++ l₂) + HL Γ (l₂ ++ l₃) := by sorry
