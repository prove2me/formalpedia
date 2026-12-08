-- Prove2me | Theorems.hex_cd.hex_52.Thm_StabPolytopeMagic_theorem_4
-- name    : StabPolytopeMagic.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:10.752755+00:00
-- url     : https://prove2.me/theorems/cd52815a-6f00-581e-b59a-008d1cd6b557
-- title:
--   Theorem 4 — the Pauli-norm criterion $\mathcal D(\rho)>1$ has a sharp detection transition at $k=2d/\pi$
-- statement:
--   **Theorem 4 (Pauli norm detection transition).** Let $d=2^n$ and $\rho\sim\pi_{d,k}$. For every $\varepsilon\in(0,1)$,
--   $$k\le(1-\varepsilon)\frac{2d}{\pi}\implies\Pr[\mathcal D(\rho)>1]\to1,\qquad k\ge(1+\varepsilon)\frac{2d}{\pi}\implies\Pr[\mathcal D(\rho)>1]\to0\qquad(14),$$
--   as $d\to\infty$, where $\mathcal D$ is the normalized Pauli norm (13). Explicitly: for every $\varepsilon\in(0,1)$ and every sequence $k(n)\ge1$, if eventually $k(n)\le(1-\varepsilon)2d/\pi$ then $\pi_{d,k(n)}\{\mathcal D>1\}\to1$, and if eventually $k(n)\ge(1+\varepsilon)2d/\pi$ then $\pi_{d,k(n)}\{\mathcal D>1\}\to0$.
--
--   Differences from the source:
--   - reading: "k ≤ … ⟹ Pr → 1, k ≥ … ⟹ Pr → 0 as d → ∞" (Eq. (14)) → for every environment-dimension sequence k(n) ≥ 1 whose window condition holds for all large n, the probability converges as n → ∞ (d = 2^n); reason: the paper's k = k(d) is arbitrary in the window; quantifying over all sequences is equivalent to uniform convergence over the window and covers every choice
--   - encoding: |Tr(Pρ)| → complex modulus ‖Tr(P_σ ρ)‖; reason: Tr(Pρ) is real for Hermitian ρ, so the modulus is its absolute value
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 4, p. 4

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Theorem 4 (Pauli norm detection transition), arXiv:2609.03944v3, p. 4. Let `d = 2^n` and
`ρ ∼ π_{d,k}`. For every `ε ∈ (0,1)` and every environment-dimension sequence `k = k(n) ≥ 1`, as
`n → ∞`: if eventually `k ≤ (1 − ε) 2d/π` then `Pr[D(ρ) > 1] → 1`, and if eventually
`k ≥ (1 + ε) 2d/π` then `Pr[D(ρ) > 1] → 0` (Eq. (14)). -/
theorem theorem_4 (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) :
    ((∀ᶠ n in atTop, (k n : ℝ) ≤ (1 - ε) * (2 * (2 : ℝ) ^ n / Real.pi)) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n)
        {ρ | 1 < paulinorm n ρ}).toReal) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, (1 + ε) * (2 * (2 : ℝ) ^ n / Real.pi) ≤ (k n : ℝ)) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n)
        {ρ | 1 < paulinorm n ρ}).toReal) atTop (𝓝 0)) := by sorry

end StabPolytopeMagic
