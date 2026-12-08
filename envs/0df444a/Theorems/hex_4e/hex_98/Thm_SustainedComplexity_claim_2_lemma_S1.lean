-- Prove2me | Theorems.hex_4e.hex_98.Thm_SustainedComplexity_claim_2_lemma_S1
-- name    : SustainedComplexity.claim_2_lemma_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:53.650203+00:00
-- url     : https://prove2.me/theorems/4e9808f5-2eb5-550b-a768-3feae59c5df0
-- title:
--   Claim 2 (proof of Lemma S1) — (H2)_{n+1} for 0 < J_n < min{1, ∆/(4√2), 6C, λ/(2C₂k)} and g_n > max{(10/3)(h̃/J_n + 4), 2k(2C₁ + C₂ + 1280), 2560k/λ, 2560k/(χJ_n)}
-- statement:
--   Setting (the induction step of the proof of Lemma S1): $n\ge1$, $k\ge1$; $(H1)_n$ and $(H2)_n$ hold, the latter with real analytic branches $\tilde E_\mu=\tilde E^{(n)}_\mu$ of $\tilde H_n(x)$ on the open interval $I_n=(a,b)$; $\xi>0$ and $\xi_0$ with $[\xi_0-\xi,\xi_0+\xi]\subseteq I_n$ on which $\sum m_\mu\tilde E_\mu$, $\sum m_\mu\tilde E'_\mu$, $\sum m_\mu\tilde E''_\mu$ vanish for no multiplicity vector $m$; $h_n=\xi_0$; $\lambda=\min_{m,\,|x-h_n|\le\xi}|\sum_\mu m_\mu\tilde E'_\mu(x)|$.
--
--   Claim 2: let $\chi=\min_{m,\,|x-h_n|\le\xi}|\sum_\mu m_\mu\tilde E''_\mu(x)|$, $C_1,C_2>0$ bounds of $|\tilde E'_\mu|,|\tilde E''_\mu|$ on $(h_n-\xi,h_n+\xi)$ (the constants of Claim 1), $\Delta$ the gap of $\tilde H_n(h_n)$ (least distance between two of its energies) and $\tilde h=\|\tilde H_n(h_n)\|_{\rm op}$. There is a constant $C>0$ such that $(H2)_{n+1}$ holds whenever $0<J_n<\min\{1,\Delta/(4\sqrt2),6C,\lambda/(2C_2k)\}$ and $g_n>\max\{\tfrac{10}{3}(\tilde h/J_n+4),2k(2C_1+C_2+1280),2560k/\lambda,2560k/(\chi J_n)\}$.
--
--   Differences from the source:
--   - reading: (H2)_n, ξ, ξ₀, α, λ, χ as introduced in the proof → the interval I_n = (a, b), the branches, ξ, ξ₀ and the minima α, λ, χ (sInf over multiplicity vectors and |x − h_n| ≤ ξ, attained) are binders with their defining properties; reason: the claim lives inside the induction step; its objects are fixed by the text before it
--   - encoding: new parameters h_n, g_n, J_n of H_{n+1} → the sequences h, g, J updated at index n − 1 (h_n = ξ₀); reason: qubit j is index j − 1; H_n does not read index n − 1
--   - generalization: C₁ and C₂ are the constants from Claim 1 → every choice of positive bounds C₁, C₂ of |Ẽ′_μ|, |Ẽ″_μ| on (h_n − ξ, h_n + ξ), with C existential after them; reason: Claim 1 fixes C₁, C₂ only as such bounds; the paper's constants are one choice
--   - reading: ∆/4√2 → ∆/(4√2); reason: the proof uses J_n ≤ ∆/(4√2) (SM p. 9)
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Claim 2 in the proof of Lemma S1, SM p. 9 (PDF 18)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_dd.hex_17.Def_SustainedComplexity_Chain
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Claim 2 (proof of Lemma S1).** arXiv:2609.26885v2, Claim 2 in the proof of Lemma S1,
SM p. 9 (PDF 18).

Induction step, part 2, in the setting of Claim 1 (`(H1)_n`, `(H2)_n` with branches `f` on
`I_n = (a, b)`, `ξ`, `h_n = ξ₀`, `λ`, and bounds `C₁, C₂ > 0` of `|Ẽ'_μ|`, `|Ẽ''_μ|` on
`(h_n − ξ, h_n + ξ)`), with `χ` the minimum of `|∑ m_μ Ẽ''_μ(x)|` over the multiplicity vectors and
`|x − h_n| ≤ ξ`, `∆` the gap of `H̃_n(h_n)` (the least distance between two of its energies) and
`h̃ = ‖H̃_n(h_n)‖_op`: there is a constant `C > 0` such that `(H2)_{n+1}` holds for
`0 < J_n < min{1, ∆/(4√2), 6C, λ/(2C₂k)}` and
`g_n > max{(10/3)(h̃/J_n + 4), 2k(2C₁ + C₂ + 1280), 2560k/λ, 2560k/(χJ_n)}`. -/
theorem claim_2_lemma_S1 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (h g J : ℕ → ℝ)
    (hH1 : HypH1 n k h g J) (a b : ℝ) (f : Config (Fin n) → ℝ → ℝ)
    (hf : IsAnalyticBranches n h g J a b f)
    (hf2 : ∀ m, IsMultiplicityVector k m →
      ¬ ∀ x ∈ Set.Ioo a b, ∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x = 0)
    (ξ₀ ξ : ℝ) (hξ : 0 < ξ) (hI : Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ⊆ Set.Ioo a b)
    (hnz : ∀ m, IsMultiplicityVector k m → ∀ x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ),
      ∑ μ, (m μ : ℝ) * f μ x ≠ 0 ∧ ∑ μ, (m μ : ℝ) * deriv (f μ) x ≠ 0 ∧
        ∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x ≠ 0)
    (lam : ℝ)
    (hlam : lam = sInf {y : ℝ | ∃ (m : Config (Fin n) → ℤ) (x : ℝ), IsMultiplicityVector k m ∧
      x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ∧ y = |∑ μ, (m μ : ℝ) * deriv (f μ) x|})
    (χ : ℝ)
    (hχ : χ = sInf {y : ℝ | ∃ (m : Config (Fin n) → ℤ) (x : ℝ), IsMultiplicityVector k m ∧
      x ∈ Set.Icc (ξ₀ - ξ) (ξ₀ + ξ) ∧ y = |∑ μ, (m μ : ℝ) * deriv (deriv (f μ)) x|})
    (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hbd : ∀ μ, ∀ x ∈ Set.Ioo (ξ₀ - ξ) (ξ₀ + ξ),
      |deriv (f μ) x| ≤ C₁ ∧ |deriv (deriv (f μ)) x| ≤ C₂)
    (Δ : ℝ) (hΔ : Δ = sInf {y : ℝ | ∃ μ ν : Config (Fin n), μ ≠ ν ∧ y = |f μ ξ₀ - f ν ξ₀|})
    (htil : ℝ) (htil_def : htil = opNorm (tildeHam n h g J ξ₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Jn gn : ℝ, 0 < Jn →
      Jn < min (min 1 (Δ / (4 * Real.sqrt 2))) (min (6 * C) (lam / (2 * C₂ * k))) →
      max (max ((10 / 3) * (htil / Jn + 4)) (2 * k * (2 * C₁ + C₂ + 1280)))
        (max (2560 * k / lam) (2560 * k / (χ * Jn))) < gn →
      HypH2 (n + 1) k (Function.update h (n - 1) ξ₀) (Function.update g (n - 1) gn)
        (Function.update J (n - 1) Jn) := by sorry

end SustainedComplexity
