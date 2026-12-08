-- Prove2me | Theorems.hex_59.hex_cd.Thm_IndistCorr_eq_90_optimal_witness
-- name    : IndistCorr.eq_90_optimal_witness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:26.014964+00:00
-- url     : https://prove2.me/theorems/59cdfd53-9c04-5815-b7b9-89213a94fd86
-- title:
--   Eq. (90): $W=1_s-\frac K{k-1}P$, $P$ the projector onto $\frac1{\sqrt K}\sum_a|a,a\rangle$, is an optimal bosonic Slater witness of class $k$ (corrected: normalized $|\Psi\rangle$)
-- statement:
--   For $2\le k\le K$, the operator
--   $$W=1_s-\frac K{k-1}P\qquad(90)$$
--   on $S(\mathbb C^K\otimes\mathbb C^K)$, where $P$ is the projector onto the maximally correlated state $|\Psi\rangle=\frac1{\sqrt K}\sum_{a=1}^K|a,a\rangle$, is an optimal bosonic Slater witness of class $k$.
--
--   Differences from the source:
--   - correction: |Ψ⟩ = (1/√K) Σₐ b†ₐb†ₐ|Ω⟩ (norm √2) → P = projector onto the normalized (1/√K) Σₐ |a,a⟩; reason: notation: b†ₐb†ₐ|Ω⟩ has norm √2, and "P is a projector onto" a state requires the normalized vector (first quantization of (1/√(2K)) Σₐ b†ₐb†ₐ|Ω⟩)
--   - reading: "witness of Slater number k" (range of k not printed) → 2 ≤ k ≤ K; reason: Definition 5.3' requires k ≥ 2 and bosonic Slater ranks are ≤ K
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (90), p. 32 (PDF 32)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (90)** (arXiv:quant-ph/0203060v1, p. 32). For `2 ≤ k ≤ K`, `W = 1_s − (K/(k−1)) P`, with
`P` the projector onto the maximally correlated state `|Ψ⟩ = (1/√K) Σₐ |a,a⟩`, is an optimal
bosonic Slater witness of class `k` on `S(ℂ^K⊗ℂ^K)`. -/
theorem eq_90_optimal_witness (K k : ℕ) (hk : 2 ≤ k) (hkK : k ≤ K) :
    IsOptimalWitnessB K k (symId K - ((K : ℂ) / ((k : ℂ) - 1)) •
      proj (fun x : Fin K × Fin K => if x.1 = x.2 then ((Real.sqrt K : ℂ))⁻¹ else 0)) := by sorry

end IndistCorr
