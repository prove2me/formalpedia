-- Prove2me | Theorems.hex_7e.hex_5b.Thm_PartialTraceState_isDensityMatrix_kronecker_marginals
-- name    : PartialTraceState.isDensityMatrix_kronecker_marginals
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:49.70394+00:00
-- url     : https://prove2.me/theorems/7e5ba56f-c12f-53ea-a9cc-40d1b9a6b0e6
-- title:
--   The product of the marginals of a bipartite state is a state
-- statement:
--   The product of the marginals of a bipartite state is a state: if `ρ` is a density matrix on
--   `H_A ⊗ H_B` (positive semidefinite with unit trace), then `ρ_A ⊗ ρ_B` is a density matrix on
--   `H_A ⊗ H_B`, where `ρ_A = Tr_B ρ` and `ρ_B = Tr_A ρ`. Positivity is the positivity of each
--   marginal together with positivity of the Kronecker product, and the trace is
--   `tr(ρ_A ⊗ ρ_B) = tr ρ_A · tr ρ_B = 1 · 1 = 1`. This is the closure fact needed whenever the
--   product of the marginals of a state is substituted into a statement quantified over all states,
--   as in the Gibbs variational principle.
-- source:
--   Derived statements, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: the two partial traces are trace preserving and positive, and the product of the marginals of a state is a state. Submitted as the closure facts needed to substitute the product of the marginals of a thermal state into the Gibbs variational principle (Wolf, Verstraete, Hastings, Cirac, arXiv:0704.3906v2, p.2).

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem isDensityMatrix_kronecker_marginals {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix (A × B) (A × B) ℂ} (hM : IsDensityMatrix M) :
    IsDensityMatrix (traceRight M ⊗ₖ traceLeft M) := by sorry

end PartialTraceState
