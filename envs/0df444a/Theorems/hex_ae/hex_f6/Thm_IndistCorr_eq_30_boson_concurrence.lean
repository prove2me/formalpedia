-- Prove2me | Theorems.hex_ae.hex_f6.Thm_IndistCorr_eq_30_boson_concurrence
-- name    : IndistCorr.eq_30_boson_concurrence
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:31.527255+00:00
-- url     : https://prove2.me/theorems/aef63eaf-1311-5e54-9b40-3c5e2ea87af1
-- title:
--   Eq. (30): $C(|v\rangle)=|\langle\tilde v|v\rangle|=4|AC-B^2|=|4\det v|$; $SU(2)$-invariant; zero iff bosonic Slater rank one
-- statement:
--   For two bosons with a two-dimensional single-particle space and $v=\begin{pmatrix}A&B\\B&C\end{pmatrix}$, the concurrence (the modulus of the scalar product of $|v\rangle$ with its dual $|\tilde v\rangle=D|v\rangle$, $D=RK$) is
--   $$C(|v\rangle)=|\langle\tilde v|v\rangle|=4|AC-B^2|=|4\det v|;\qquad(30)$$
--   $C(|v\rangle)$ is invariant under $SU(2)$ transformations $v\mapsto UvU^T$ of the single-particle space, and a (normalized) state has $C(|v\rangle)=0$ if and only if it has bosonic Slater rank one.
--
--   Differences from the source:
--   - generalization: formula and SU(2) invariance for the coefficient matrix of a normalized state (2|A|² + 4|B|² + 2|C|² = 1) → for every symmetric 2×2 v; reason: both are homogeneous identities in v; normalized v are an instance
--   - encoding: S(ℂ²⊗ℂ²), its states and D = RK → 3×3 matrices in the ordered basis of (29); D = bosDualMat·K computed from (27)-(28); reason: coordinates in the paper's own basis of (29)
--   - encoding: bosonic Slater rank = number of nonzero entries of (9) → rank(v); reason: (9) has rank r and v ↦ UvUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (30), p. 15 (PDF 15)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (30)** (arXiv:quant-ph/0203060v1, p. 15). For a two-boson state with a two-dimensional
single-particle space, `v = [[A, B], [B, C]]`: `C(|v⟩) = |⟨ṽ|v⟩| = 4|AC − B²| = |4 det v|`;
`C(|v⟩)` is invariant under `SU(2)` single-particle transformations `v ↦ U v Uᵀ`; and
`C(|v⟩) = 0` if and only if `|v⟩` has bosonic Slater rank one. -/
theorem eq_30_boson_concurrence :
    (∀ A B C : ℂ, bosConcurrence (bosCoord !![A, B; B, C]) = 4 * ‖A * C - B ^ 2‖ ∧
      bosConcurrence (bosCoord !![A, B; B, C]) = ‖4 * (!![A, B; B, C]).det‖) ∧
    (∀ v : Matrix (Fin 2) (Fin 2) ℂ, vᵀ = v → ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ,
      bosConcurrence (bosCoord (U * v * Uᵀ)) = bosConcurrence (bosCoord v)) ∧
    (∀ v : Matrix (Fin 2) (Fin 2) ℂ, IsBosState2 v →
      (bosConcurrence (bosCoord v) = 0 ↔ bosSlaterRank v = 1)) := by sorry

end IndistCorr
