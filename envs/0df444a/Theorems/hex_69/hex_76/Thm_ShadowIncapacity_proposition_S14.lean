-- Prove2me | Theorems.hex_69.hex_76.Thm_ShadowIncapacity_proposition_S14
-- name    : ShadowIncapacity.proposition_S14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:17.582801+00:00
-- url     : https://prove2.me/theorems/69760189-2fe3-5794-8b8e-589c459b8578
-- title:
--   Proposition S14 — the Choi state ω^Λ is one-copy distillable
-- statement:
--   The normalized Choi state $\omega^\Lambda_{AB}$ is one-copy distillable: there are local rank-two projections $P_A$, $P_B$ such that $(P_A\otimes P_B)\,\omega^\Lambda\,(P_A\otimes P_B)$ is nonzero and, as a two-qubit state, entangled.
--
--   Differences from the source:
--   - encoding: local rank-two projections P_A, P_B and the resulting two-qubit state → isometries W_A, W_B : ℂ² → ℂ³ (P = W W†) and the operator (W_A ⊗ W_B)† ω^Λ (W_A ⊗ W_B), required nonzero and not separable; reason: every rank-two projection is W W† for an isometry W, which identifies its range with a qubit; separability is invariant under positive scaling, so normalization is immaterial
-- source:
--   arXiv:2607.24693v3, Proposition S14, p. S18, PDF 27

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S14** (One-copy distillability; arXiv:2607.24693v3, p. S18). The normalized Choi
state `ω^Λ_{AB}` is one-copy distillable: local rank-two projections on one copy produce an entangled
two-qubit state with nonzero probability. -/
theorem proposition_S14 : OneCopyDistillable choiStateΛ := by sorry

end ShadowIncapacity
