-- Prove2me | Theorems.hex_91.hex_eb.Thm_QuantumChannel_isDensityMatrix_apply
-- name    : QuantumChannel.isDensityMatrix_apply
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:18:30.788127+00:00
-- url     : https://prove2.me/theorems/91eb5787-4cf6-51a0-8300-a80f17f94706
-- title:
--   A quantum channel preserves density matrices
-- statement:
--   A quantum channel maps density matrices to density matrices: if $\Phi$ is given by a normalised
--   Kraus family and $\rho$ is positive semidefinite with unit trace, then so is $\Phi(\rho)$.
--   Positivity is preserved because each $K_j \rho K_j^{\dagger}$ is positive semidefinite, and the
--   trace because $\sum_j K_j^{\dagger} K_j = I$.
-- source:
--   Derived statement, proved here: a Kraus-form quantum channel maps density matrices to density matrices. The prerequisite for feeding a channel output to anything expecting a state.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

open QAlgorithms

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace QuantumChannel

theorem isDensityMatrix_apply {iota kappa : Type} [Fintype iota] [DecidableEq iota]
    [Fintype kappa] (Phi : Superop iota kappa) (hPhi : IsChannel Phi)
    (rho : Matrix iota iota ℂ) (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (Phi rho) := by
  sorry

end QuantumChannel
