-- Prove2me | Theorems.hex_94.hex_7e.Thm_SumsDifferences_CoupledEntropy_coupled_link
-- name    : SumsDifferences.CoupledEntropy.coupled_link
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:59:20.476367+00:00
-- url     : https://prove2.me/theorems/947ec867-035d-4bc1-9862-f998a904c0e5
-- title:
--   Coupled Entropy: coupled link
-- statement:
--   **The coupled Ruzsa triangle inequality** (Lemma 3.2).  If the pairs in `Γ` have pairwise distinct differences, then for
--   every law `W`: `log #Γ + H(W) ≤ H(X₁ + W) + H(Y₁ + W)`, because
--   `(X₁, Y₁, W) ↦ (X₁ + W, Y₁ + W)` is injective.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L426-L467
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L426-L467

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.coupled_link {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {w : AddMonoidAlgebra ℝ G} (hw : IsLaw w) :
    Real.log #Γ + ent w ≤ ent (margFst Γ * w) + ent (margSnd Γ * w) := by sorry
