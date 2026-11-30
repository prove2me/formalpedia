-- Prove2me | Theorems.hex_87.hex_1a.Thm_PauliMatrix_IsAnticommuting_trace_mul
-- name    : PauliMatrix.IsAnticommuting.trace_mul
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:44:58.879345+00:00
-- url     : https://prove2.me/theorems/871a4e13-1ffd-5349-b9f2-0564e8f3ceef
-- title:
--   Trace orthogonality of Pauli-type anticommuting matrices
-- statement:
--   Let $A_a$ be complex $2\times2$ matrices indexed by a set $J$ with decidable equality. Assume $A_aA_b+A_bA_a=2\delta_{ab}I_2$ for all $a,b\in J$, where $\delta_{ab}$ is the Kronecker delta and $I_2$ is the identity matrix. For all $a,b\in J$, the ordinary matrix trace satisfies
--
--   $$
--   \operatorname{tr}(A_aA_b)=2\delta_{ab}.
--   $$
--
--   This is the trace-pairing normalization that makes the generators orthogonal.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/PauliMatrices/Anticommuting.lean#L75-L79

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

variable {ι : Type*} [DecidableEq ι] {τ : ι → Matrix (Fin 2) (Fin 2) ℂ} (hτ : IsAnticommuting τ)

include hτ

theorem PauliMatrix.IsAnticommuting.trace_mul (a b : ι) : (τ a * τ b).trace = if a = b then 2 else 0 := by sorry
