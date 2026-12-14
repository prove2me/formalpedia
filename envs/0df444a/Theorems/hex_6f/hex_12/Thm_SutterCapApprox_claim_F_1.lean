-- Prove2me | Theorems.hex_6f.hex_12.Thm_SutterCapApprox_claim_F_1
-- name    : SutterCapApprox.claim_F_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:04.377072+00:00
-- url     : https://prove2.me/theorems/6f12e7a0-b4cd-50be-b6f3-5a1a9a8d1a64
-- title:
--   Claim F.1: $\||r_1\rangle-|r_2\rangle\|_1\le N\|r_1-r_2\|_1$ for the universal encoder
-- statement:
--   For $N\ge2$, the function $R\ni r\mapsto|r\rangle\in\mathbb C^N$ of Remark 4.1 satisfies $\||r_1\rangle-|r_2\rangle\|_1\le N\|r_1-r_2\|_1$ for all $r_1,r_2\in R$ ($\ell^1$ norms on $\mathbb C^N$ and $\mathbb R^{2N-2}$).
--
--   Differences from the source:
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
--   - encoding: N = dim H_A for the encoder of Remark 4.1 → hypothesis 2 ≤ N; reason: Remark 4.1's box has the factor [0, 2π] for θ_{N−1}, which needs N ≥ 2
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim F.1 (proof of Lemma 4.6), p. 29

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim F.1 (proof of Lemma 4.6), arXiv:1407.8202v1, p. 29. The function `R ∋ r ↦ |r⟩ ∈ ℂ^N`
of Remark 4.1 satisfies `‖|r₁⟩ − |r₂⟩‖₁ ≤ N ‖r₁ − r₂‖₁`. -/
theorem claim_F_1 {N : ℕ} (hN : 2 ≤ N) :
    ∀ r1 ∈ encR N, ∀ r2 ∈ encR N, l1C (encV N r1 - encV N r2) ≤ (N : ℝ) * l1P (r1 - r2) := by sorry

end SutterCapApprox
