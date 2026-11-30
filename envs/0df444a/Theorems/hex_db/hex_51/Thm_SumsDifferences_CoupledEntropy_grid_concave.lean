-- Prove2me | Theorems.hex_db.hex_51.Thm_SumsDifferences_CoupledEntropy_grid_concave
-- name    : SumsDifferences.CoupledEntropy.grid_concave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:01.003419+00:00
-- url     : https://prove2.me/theorems/db51090a-6d15-559f-a518-cfca367bbc13
-- title:
--   Coupled Entropy: grid concave
-- statement:
--   **Grid concavity lemma** (Lemma 3.3).  The array `h(i, j) = H(μ^i ν^j)` is discretely
--   concave and nondecreasing along each axis.  These are the only properties of `h` used by the grid
--   lemma (Proposition 5.1), besides the links and the two-copy inequality.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CoupledEntropyCore.lean#L67-L84
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CoupledEntropyCore.lean#L67-L84

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.grid_concave {μ ν : AddMonoidAlgebra ℝ G} (hμ : IsLaw μ) (hν : IsLaw ν) (i j : ℕ) :
    (ent (P μ ν (i + 2) j) + ent (P μ ν i j) ≤ 2 * ent (P μ ν (i + 1) j)) ∧
    (ent (P μ ν i (j + 2)) + ent (P μ ν i j) ≤ 2 * ent (P μ ν i (j + 1))) ∧
    ent (P μ ν i j) ≤ ent (P μ ν (i + 1) j) ∧ ent (P μ ν i j) ≤ ent (P μ ν i (j + 1)) := by sorry
