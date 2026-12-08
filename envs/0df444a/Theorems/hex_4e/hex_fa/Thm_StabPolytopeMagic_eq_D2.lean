-- Prove2me | Theorems.hex_4e.hex_fa.Thm_StabPolytopeMagic_eq_D2
-- name    : StabPolytopeMagic.eq_D2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:54.58546+00:00
-- url     : https://prove2.me/theorems/4efa92b0-f1a7-554a-89e2-0130a54b2cb6
-- title:
--   Eqs. (D1)-(D2) (proof of Theorem 4) — $x_P=2B-1$ with $B\sim\mathrm{Beta}(dk/2,dk/2)$, $\mathbb E|\mathrm{Tr}(P\rho)|=\Gamma(\frac{dk+1}2)/(\sqrt\pi\,\Gamma(\frac{dk}2+1))$ and the mean Pauli norm
-- statement:
--   Let $n,k\ge1$, $d=2^n$, $\rho\sim\pi_{d,k}$. For every nonidentity Pauli string $P$, $x_P=\mathrm{Tr}(P\rho)=2B-1$ with $B\sim\mathrm{Beta}(dk/2,dk/2)$ (the law of $(1+\mathrm{Tr}(P\rho))/2$ under $\pi_{d,k}$ is the beta distribution with both parameters $dk/2$),
--   $$\mathbb E|\mathrm{Tr}(P\rho)|=\frac{\Gamma((dk+1)/2)}{\sqrt\pi\,\Gamma(dk/2+1)}\qquad(D1),$$
--   and
--   $$\mu_{d,k}:=\mathbb E\,\mathcal D(\rho)=\frac1d+\frac{d^2-1}{d}\,\frac{\Gamma((dk+1)/2)}{\sqrt\pi\,\Gamma(dk/2+1)}\qquad(D2).$$
--
--   Differences from the source:
--   - encoding: "B ∼ Beta(dk/2, dk/2)", x_P = 2B − 1 → the image of inducedMeasure under ρ ↦ (1 + Re Tr(P_σ ρ))/2 equals Mathlib's betaMeasure (dk/2) (dk/2); reason: B = (1 + x_P)/2, so the law of B is the pushforward of π_{d,k}; Tr(Pρ) is real for Hermitian ρ
--   - encoding: |Tr(Pρ)|, E → complex modulus ‖Tr(P_σ ρ)‖; Bochner integrals against inducedMeasure; reason: Tr(Pρ) is real for Hermitian ρ; the integrands are bounded and continuous, hence integrable
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (D2) (proof of Theorem 4), p. 9

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eqs. (D1)-(D2) (proof of Theorem 4), arXiv:2609.03944v3, p. 9. For `ρ ∼ π_{d,k}` and every
nonidentity Pauli string `P`, `x_P = Tr(Pρ) = 2B − 1` with `B ∼ Beta(dk/2, dk/2)` (the law of
`(1 + Tr(Pρ))/2` is the beta distribution), `E|Tr(Pρ)| = Γ((dk+1)/2)/(√π Γ(dk/2+1))` (D1), and
`µ_{d,k} := E D(ρ) = 1/d + (d² − 1)/d · Γ((dk+1)/2)/(√π Γ(dk/2+1))` (D2). -/
theorem eq_D2 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∀ σ : PauliIdx n,
      (inducedMeasure (QAlgorithms.Qubits n) k).map
          (fun ρ => (1 + (trace (pauli σ.1 * ρ)).re) / 2) =
        ProbabilityTheory.betaMeasure ((2 : ℝ) ^ n * k / 2) ((2 : ℝ) ^ n * k / 2)) ∧
    (∀ σ : PauliIdx n,
      ∫ ρ, ‖trace (pauli σ.1 * ρ)‖ ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        Real.Gamma (((2 : ℝ) ^ n * k + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((2 : ℝ) ^ n * k / 2 + 1))) ∧
    ∫ ρ, paulinorm n ρ ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
      1 / (2 : ℝ) ^ n + (((2 : ℝ) ^ n) ^ 2 - 1) / (2 : ℝ) ^ n *
        (Real.Gamma (((2 : ℝ) ^ n * k + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((2 : ℝ) ^ n * k / 2 + 1))) := by sorry

end StabPolytopeMagic
