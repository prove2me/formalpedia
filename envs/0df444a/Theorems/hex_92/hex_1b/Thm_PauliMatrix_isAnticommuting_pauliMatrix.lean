-- Prove2me | Theorems.hex_92.hex_1b.Thm_PauliMatrix_isAnticommuting_pauliMatrix
-- name    : PauliMatrix.isAnticommuting_pauliMatrix
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:04.229135+00:00
-- url     : https://prove2.me/theorems/921bb102-0ae6-5cc4-af96-7af4f90d9222
-- title:
--   The three spatial Pauli matrices form an anticommuting family
-- statement:
--   Let $\sigma_1,\sigma_2,\sigma_3$ be the standard spatial Pauli matrices over $\mathbb C$, and write $I_2$ for the identity and $\delta_{ab}$ for the Kronecker delta. For $a,b\in\{1,2,3\}$,
--
--   $$
--   \sigma_a\sigma_b+\sigma_b\sigma_a=2\delta_{ab}I_2.
--   $$
--
--   These matrices realize the maximal cardinality of a two-by-two anticommuting family.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/PauliMatrices/Anticommuting.lean#L128-L132

import Definitions.hex_39.hex_d5.Def_PhyslibAlpha_Relativity_PauliMatrices_Anticommuting
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/

/-!

# Three anticommuting matrices are the most `2 × 2` can hold

## i. Overview

A family `τ` of `2 × 2` complex matrices is anticommuting when `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`:
each `τ_a` squares to `1` and two different ones anticommute. Conjugating `τ_a` by another
member reverses its sign, so every member is traceless, and the trace pairs the members with
each other and with `1` orthonormally. Together with `1` they are linearly independent in the
four dimensional space of `2 × 2` matrices, so such a family has at most three members. The
Pauli matrices `σ1, σ2, σ3` attain the bound: they are a maximal anticommuting family, one for
each axis of space.

## ii. Key results

- `IsAnticommuting` : the relation `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`.
- `IsAnticommuting.trace_mul`, `IsAnticommuting.trace_eq_zero` : the trace pairing.
- `IsAnticommuting.linearIndependent` : the members together with `1` are independent.
- `IsAnticommuting.card_le_three` : an anticommuting family has at most three members.
- `isAnticommuting_pauliMatrix` : the Pauli matrices are anticommuting.
- `isGreatest_card_isAnticommuting` : the largest anticommuting family has three members.

## iii. Table of contents

- A. Anticommuting families
- B. At most three members
- C. The Pauli matrices attain the bound

## iv. References

* W. Pauli, *Zur Quantenmechanik des magnetischen Elektrons*, Z. Phys. 43 (1927) 601–623.

-/

open PauliMatrix

open Matrix

/-!

## A. Anticommuting families

-/

/-!

## C. The Pauli matrices attain the bound

-/

theorem PauliMatrix.isAnticommuting_pauliMatrix : IsAnticommuting fun i : Fin 3 => pauliMatrix (Sum.inr i) := by sorry
