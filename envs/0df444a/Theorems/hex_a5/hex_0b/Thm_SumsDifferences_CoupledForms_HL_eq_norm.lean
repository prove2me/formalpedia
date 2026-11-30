-- Prove2me | Theorems.hex_a5.hex_0b.Thm_SumsDifferences_CoupledForms_HL_eq_norm
-- name    : SumsDifferences.CoupledForms.HL_eq_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:44:51.940645+00:00
-- url     : https://prove2.me/theorems/a50b3bf2-59b4-5c6b-a907-19ad6923e07f
-- title:
--   Coupled Forms: HL eq norm
-- statement:
--   **Normal-form lemma for determination** (rules (R1)–(R3)).  If `hlEq l₁ l₂` evaluates to
--   `true`, i.e. the two lists of forms span the same lattice after closing under
--   "`X_k − Y_k` gives `(X_k, Y_k)`", up to exchanging the copies, then they have the same joint entropy.
--   Uses are closed by `decide`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L201-L207
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L201-L207

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HL_eq_norm {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l₁ l₂ : List V4} (h : hlEq l₁ l₂ = true) : HL Γ l₁ = HL Γ l₂ := by sorry
