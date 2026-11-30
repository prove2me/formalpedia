-- Prove2me | Theorems.hex_c6.hex_61.Thm_PauliMatrix_sum_pauliLower_mul_pauliLower
-- name    : PauliMatrix.sum_pauliLower_mul_pauliLower
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:53.119331+00:00
-- url     : https://prove2.me/theorems/c6614bdf-5c45-4e3a-91f8-dcf8379738b5
-- title:
--   Fierz completeness relation for the covariant Pauli matrices
-- statement:
--   Let $\sigma_\rho$ for $\rho\in\{0,1,2,3\}$ be the covariant Pauli matrices, including the temporal matrix, with the index lowered using signature $(+,-,-,-)$. For matrix entry indices $\alpha,\alpha\prime,\beta,\beta\prime\in\{0,1\}$, let $\delta$ denote the Kronecker delta. Then
--
--   $$
--   \sum_{\rho=0}^{3}(\sigma_\rho)_{\beta^\prime\beta}(\sigma_\rho)_{\alpha\alpha^\prime}=2\delta_{\alpha\beta}\delta_{\alpha^\prime\beta^\prime}.
--   $$
--
--   This component identity expresses completeness of the four matrices, with normalization two.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/PauliMatrices/SelfAdjoint.lean#L70-L77

import Definitions.hex_ae.hex_89.Def_PhyslibAlpha_Relativity_MinkowskiMatrix
import Definitions.hex_c3.hex_20.Def_PhyslibAlpha_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/

/-!
# The covariant Pauli matrices as plain matrices

The Pauli matrices with the vector index lowered, and their completeness relation.

## i. Overview

`Physlib.Relativity.PauliMatrices.SelfAdjoint` carries the Pauli matrices as self-adjoint
matrices and as the basis `pauliBasis'` of the self-adjoint `2 × 2` matrices. Contracting
them against tensor components needs them as plain matrices, which is `pauliLower μ`, the
matrix underlying `pauliSelfAdjoint' μ`; `pauliBasis'_coe` identifies it with the basis vector
and `pauliLower_eq_smul` with `η_{μμ} σ^μ`. The Fierz completeness relation
`sum_pauliLower_mul_pauliLower` then says that these four matrices span the `2 × 2` matrices,
with the trace pairing as the duality and normalisation `2`; it is the relation which turns a
sum over a Lorentz index into a pair of Kronecker deltas on the spinor indices.

## ii. Key results

- `PauliMatrix.pauliLower` : the covariant Pauli matrices as plain matrices.
- `PauliMatrix.pauliBasis'_coe` : they underlie the basis `pauliBasis'`.
- `PauliMatrix.pauliLower_eq_smul` : lowering the index multiplies by the metric entry.
- `PauliMatrix.sum_pauliLower_mul_pauliLower` : the Fierz completeness relation.

## iii. Table of contents

- A. The covariant Pauli matrices as plain matrices

## iv. References

The self-adjoint Pauli matrices and the basis `pauliBasis'` are in
`Physlib.Relativity.PauliMatrices.SelfAdjoint`.

-/

open PauliMatrix

open Matrix Module KroneckerDelta

open Complex

/-!

## A. The covariant Pauli matrices as plain matrices

-/

theorem PauliMatrix.sum_pauliLower_mul_pauliLower (α α' β β' : Fin 2) :
    ∑ ρ : Fin 1 ⊕ Fin 3, pauliLower ρ β' β * pauliLower ρ α α'
      = 2 * ((if α = β then 1 else 0) * (if α' = β' then 1 else 0)) := by sorry
