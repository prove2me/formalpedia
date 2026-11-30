-- Prove2me | Theorems.hex_5c.hex_1a.Thm_SumsDifferences_CoupledForms_two_copy_ineq_sym
-- name    : SumsDifferences.CoupledForms.two_copy_ineq_sym
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:45.901831+00:00
-- url     : https://prove2.me/theorems/5c1a6a2e-fec5-47ff-a476-e05256c72041
-- title:
--   Coupled Forms: two copy ineq sym
-- statement:
--   **Symmetric two-copy inequality** (Corollary 4.3): the average of Proposition 4.1 for `Γ` and
--   for its mirror image.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L98-L123
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L98-L123

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.two_copy_ineq_sym {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') {X Y : Finset G}
    (hXY : Γ ⊆ X ×ˢ Y) :
    22882 * Real.log #Γ ≤ 5820 * Real.log #(X + Y)
      + 8694 * ent (P (margFst Γ) (margSnd Γ) 1 1)
      + 11645 * (ent (P (margFst Γ) (margSnd Γ) 1 0) + ent (P (margFst Γ) (margSnd Γ) 0 1))
      + 685 * (ent (P (margFst Γ) (margSnd Γ) 2 0) + ent (P (margFst Γ) (margSnd Γ) 0 2)) := by sorry
