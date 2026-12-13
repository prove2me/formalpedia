-- Prove2me | Theorems.hex_85.hex_85.Thm_DupuisDecoupling_Decoupling_lemma_I_6
-- name    : DupuisDecoupling.Decoupling.lemma_I_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:12.547464+00:00
-- url     : https://prove2.me/theorems/85858960-a4bb-5424-8a57-5ce1d2234a21
-- title:
--   Lemma I.6 — $\|M\|_1=\max_V|\mathrm{Tr}[VM]|$ over partial isometries $V^{B\to A}$
-- statement:
--   For every matrix $M^{A\to B}$, $\|M\|_1=\max_{V^{B\to A}}|\mathrm{Tr}[VM]|$, the maximum over all partial isometries $V^{B\to A}$ (attained).
--
--   Differences from the source:
--   - encoding: max over partial isometries → IsGreatest of the set {|Tr[VM]| : V a partial isometry}; reason: states attainment and maximality; same claim
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.6, p. xvi

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma I.6** (p. xvi). For an arbitrary matrix `M^{A→B}`,
`‖M‖₁ = max_{V^{B→A}} |Tr[VM]|`, the maximum over all partial isometries `V^{B→A}`. -/
theorem lemma_I_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) :
    IsGreatest {r : ℝ | ∃ V : Matrix A B ℂ, IsPartialIsometry V ∧ r = ‖(V * M).trace‖}
      (WildeQIT.traceNorm M) := by sorry

end DupuisDecoupling.Decoupling
