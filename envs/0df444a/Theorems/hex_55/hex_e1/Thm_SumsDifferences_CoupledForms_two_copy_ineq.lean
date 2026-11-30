-- Prove2me | Theorems.hex_55.hex_e1.Thm_SumsDifferences_CoupledForms_two_copy_ineq
-- name    : SumsDifferences.CoupledForms.two_copy_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:48:04.769801+00:00
-- url     : https://prove2.me/theorems/55e1cdf6-2a6d-5202-915e-72f70d890c96
-- title:
--   Coupled Forms: two copy ineq
-- statement:
--   **Two-copy inequality (Proposition 4.1).**  For a coupled pair (uniform on `Γ ⊆ X × Y`, differences
--   pairwise distinct) with marginals `μ, ν` and `h(i,j) = H(μ^{*i} * ν^{*j})`:
--   `194497 log|Γ| ≤ 49470 log|X+Y| + 73899 h(1,1) + 99532 h(1,0) + 98433 h(0,1) + 4986 h(2,0) + 6659 h(0,2)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaTwoCopyLemma.lean#L1138-L1247
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaTwoCopyLemma.lean#L1138-L1247

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.two_copy_ineq {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') {X Y : Finset G}
    (hXY : Γ ⊆ X ×ˢ Y) :
    194497 * Real.log #Γ ≤ 49470 * Real.log #(X + Y)
      + 73899 * ent (P (margFst Γ) (margSnd Γ) 1 1) + 99532 * ent (P (margFst Γ) (margSnd Γ) 1 0)
      + 98433 * ent (P (margFst Γ) (margSnd Γ) 0 1) + 4986 * ent (P (margFst Γ) (margSnd Γ) 2 0)
      + 6659 * ent (P (margFst Γ) (margSnd Γ) 0 2) := by sorry
