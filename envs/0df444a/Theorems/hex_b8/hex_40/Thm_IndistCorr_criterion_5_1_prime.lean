-- Prove2me | Theorems.hex_b8.hex_40.Thm_IndistCorr_criterion_5_1_prime
-- name    : IndistCorr.criterion_5_1_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:12.063153+00:00
-- url     : https://prove2.me/theorems/b8400580-8e9c-5b2d-9406-99ae869f19ba
-- title:
--   Criterion 5.1': a bosonic state $\delta$ is a $k$-edge state iff its range contains no $|\psi_{<k}\rangle$
-- statement:
--   A bosonic mixed state $\delta$ on $S(\mathbb C^K\otimes\mathbb C^K)$ is a bosonic $k$-edge state if and only if there exists no pure state $|\psi_{<k}\rangle$ of Slater rank $<k$ with $|\psi_{<k}\rangle\in R(\delta)$.
--
--   Differences from the source:
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Criterion 5.1', p. 31 (PDF 31)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Criterion 5.1'** (arXiv:quant-ph/0203060v1, p. 31). A bosonic mixed state `δ` is a bosonic
`k`-edge state if and only if there is no `|ψ_{<k}⟩` (normalized symmetric vector of Slater rank
`< k`) in the range `R(δ)`. -/
theorem criterion_5_1_prime (K k : ℕ) (δ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (hδ : IsBosonicState δ) :
    IsEdgeB K k δ ↔ ¬ ∃ ψ, IsLtVecB K k ψ ∧ ψ ∈ rangeOp δ := by sorry

end IndistCorr
