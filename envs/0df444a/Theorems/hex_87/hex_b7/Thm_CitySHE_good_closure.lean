-- Prove2me | Theorems.hex_87.hex_b7.Thm_CitySHE_good_closure
-- name    : CitySHE.good_closure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:06.082572+00:00
-- url     : https://prove2.me/theorems/87b75ba8-20a4-56f9-93c7-c63f059a7588
-- title:
--   Addition and multiplication preserve goodness (Claims B.3, B.4)
-- statement:
--   Let $D_1$ be $(t_1,\varepsilon_1)$-good for $\mu_1$ and $D_2$ be $(t_2,\varepsilon_2)$-good for $\mu_2$, both under $s$, sampled from independent coins. Then
--   - $D_1+D_2$ is $(t_1+t_2,\ \varepsilon_1+\varepsilon_2)$-good for $\mu_1+\mu_2$, and
--   - $D_1\cdot D_2$ is $(t_1t_2,\ \varepsilon_1+t_1\varepsilon_2)$-good for $\mu_1\mu_2$.
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Homomorphic addition and multiplication preserve goodness** (Claims B.3 and B.4). For
independent `(t₁, ε₁)`- and `(t₂, ε₂)`-good distributions for `μ₁` and `μ₂`, the sum is
`(t₁ + t₂, ε₁ + ε₂)`-good for `μ₁ + μ₂`, and the product is `(t₁ t₂, ε₁ + t₁ ε₂)`-good for
`μ₁ μ₂`. -/
theorem good_closure {q n : ℕ} [NeZero q] {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : Ω₁ → Mat q n) (D₂ : Ω₂ → Mat q n) (s : Fin n → ZMod q) (μ₁ μ₂ : ZMod q)
    (t₁ t₂ : ℕ) (ε₁ ε₂ : ℝ) (h₁ : Good D₁ s μ₁ t₁ ε₁) (h₂ : Good D₂ s μ₂ t₂ ε₂) :
    Good (fun p : Ω₁ × Ω₂ => D₁ p.1 + D₂ p.2) s (μ₁ + μ₂) (t₁ + t₂) (ε₁ + ε₂) ∧
    Good (fun p : Ω₁ × Ω₂ => D₁ p.1 * D₂ p.2) s (μ₁ * μ₂) (t₁ * t₂) (ε₁ + t₁ * ε₂) := by
  sorry

end CitySHE
