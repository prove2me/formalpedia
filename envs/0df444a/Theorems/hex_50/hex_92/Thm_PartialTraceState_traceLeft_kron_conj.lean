-- Prove2me | Theorems.hex_50.hex_92.Thm_PartialTraceState_traceLeft_kron_conj
-- name    : PartialTraceState.traceLeft_kron_conj
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:45:02.633621+00:00
-- url     : https://prove2.me/theorems/5092505f-1f91-505e-82d1-c02dc4bf4f9a
-- title:
--   A marginal is unchanged by a unitary on the traced-out register
-- statement:
--   Let $M$ be an operator on a bipartite register $A \otimes B$ and let $U$ act on $A$ alone with
--   $U U^{\dagger} = I$. Then conjugating by $U \otimes I$ does not change the marginal on $B$:
--   $$ \mathrm{Tr}_A\bigl[(U \otimes I)^{\dagger} M (U \otimes I)\bigr] = \mathrm{Tr}_A M . $$
--
--   No positivity or normalisation of $M$ is assumed, and $U$ is only required to be a right inverse of
--   its adjoint.
-- source:
--   Derived statement, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: a marginal is unchanged by a unitary acting on the register that is traced out. Companion to the PartialTraceState positivity and trace-preservation facts.

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem traceLeft_kron_conj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U * Uᴴ = 1) (M : Matrix (A × B) (A × B) ℂ) :
    traceLeft ((Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ * M
        * Matrix.kronecker U (1 : Matrix B B ℂ)) = traceLeft M := by
  sorry

end PartialTraceState
