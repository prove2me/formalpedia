-- Prove2me | Theorems.hex_bb.hex_44.Thm_PartialTraceState_posSemidef_traceRight
-- name    : PartialTraceState.posSemidef_traceRight
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:49.10836+00:00
-- url     : https://prove2.me/theorems/bb444dab-f663-5c27-b873-6f5e6c0f1aee
-- title:
--   The partial trace over the second register preserves positive semidefiniteness
-- statement:
--   The partial trace over the second register maps positive semidefinite operators to positive
--   semidefinite operators: if `M ⪰ 0` on `H_A ⊗ H_B` then `Tr_B M ⪰ 0` on `H_A`.
--   Equivalently, the quadratic form of the marginal is a sum of quadratic forms of `M`: for `x` a
--   vector on `H_A`, `⟨x, (Tr_B M) x⟩ = Σ_b ⟨x ⊗ e_b, M (x ⊗ e_b)⟩`, and each summand is nonnegative.
-- source:
--   Derived statements, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: the two partial traces are trace preserving and positive, and the product of the marginals of a state is a state. Submitted as the closure facts needed to substitute the product of the marginals of a thermal state into the Gibbs variational principle (Wolf, Verstraete, Hastings, Cirac, arXiv:0704.3906v2, p.2).

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem posSemidef_traceRight {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (traceRight M).PosSemidef := by sorry

end PartialTraceState
