-- Prove2me | Theorems.hex_c7.hex_42.Thm_DiasRalphCVRepeater_single_scissor_variance
-- name    : DiasRalphCVRepeater.single_scissor_variance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:16.332542+00:00
-- url     : https://prove2.me/theorems/c742a4fb-3894-5bd7-b0c5-b65f9810a710
-- title:
--   Output variance of the single-scissor protocol, eq. (29) (corrected: (28) normalised by $P$)
-- statement:
--   For every coherent input $\alpha\in\mathbb C$, every $\chi\in[0,1)$, $\eta\in[0,1]$ and $g>0$, with $\hat X=a+a^\dagger$:
--
--   - for every $\beta$, the series defining $\langle\psi_{out}(\beta)|\hat X|\psi_{out}(\beta)\rangle$ and $\langle\psi_{out}(\beta)|\hat X^2|\psi_{out}(\beta)\rangle$ converge;
--   - both functions are Lebesgue integrable in $\beta$;
--   - the variance, with $P$ from (26), is
--   $$V=\frac{\int\langle\hat X^2\rangle d^2\beta}{P}-\Big(\frac{\int\langle\hat X\rangle d^2\beta}{P}\Big)^2=\frac{\chi^2\big(\eta(g^2+\chi^2(4\eta g^4+(\eta-1)g^2+\eta-2)+2)+\chi^2-2\big)+1}{\big((\eta-1)\chi^2+1\big)\big(\chi^2(\eta g^2+\eta-1)+1\big)}.$$
--
--   Differences from the source:
--   - correction: (28) V = ∫⟨X̂²⟩d²β − (∫⟨X̂⟩d²β)² over the unnormalised output → V = (∫⟨X̂²⟩d²β)/P − ((∫⟨X̂⟩d²β)/P)², the variance of the normalised averaged state; reason: (29) is the normalised variance: with a = (η−1)χ² + 1 and s² = g²ηχ², (29) = 1 + 4s⁴/(a(a+s²)), equal to 1 (vacuum noise) at g = 0. The literal (28) depends on α and is not (29); numerically, at α = 0.3+0.2i, χ = 0.5, η = 0.6, g = 0.8, the literal (28) is 0.594 and the normalised value is 1.0411 = (29). P and the normalised V were checked by direct numerical integration of (25)
--   - reading: X̂ in (28), not defined in the paper → X̂ = a + a†; reason: at g = 0 the output (25) is the vacuum and (29) equals 1, the vacuum variance of a + a†; with (a + a†)/√2 the vacuum variance would be 1/2
--   - reading: (24)-(25) write the NLA gain as g₁ in the amplitude and g in the displacement D(g√ηχβ₁) → one gain g in both places; reason: p. 7: the displacement is 'scaled by the gain of the NLA g₁', so g = g₁; (27) and (29) are written with g
--   - generalization: channel transmission η ∈ (0,1] → η ∈ [0,1]; reason: adds the fully lossy channel η = 0; specializes to every η ∈ (0,1]
--   - encoding: d²β, the outcome measure of the dual-homodyne measurement; ⟨ψ|ψ⟩ and ⟨X⟩, ⟨X²⟩ as expectations → Lebesgue measure (volume) on ℂ ≅ ℝ²; series ∑ₙ over Fock coefficients, with their convergence and the integrability in β stated as conclusions; reason: the paper's normalisation ∫|β⟩⟨β|d²β/… uses d²β = d(Re β)d(Im β); the convergence and integrability clauses only exclude the junk values of tsum and the Bochner integral, the paper takes them for granted
--   - encoding: single-mode states and operators on the Fock space l²(ℕ); D(γ) = exp(γa† − γ̄a) → coefficient vectors ℕ → ℂ in the number basis; D(γ) through the published Fock matrix Dependency50.P39.displacementMatrix (normal-ordered, D(γ)|0⟩ = |γ⟩), coherent states through Dependency50.P39.coherentCoefficient; reason: the number basis is an orthonormal basis of l²; same states and operators, no photon-number cutoff
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Output variance of the single-scissor protocol, eq. (29) (p. 7, unlabelled), p. 7

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output

open MeasureTheory
open scoped ComplexConjugate

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (29) (p. 7), with (28) normalised by `P`: for every coherent input
`α ∈ ℂ`, `χ ∈ [0,1)`, `η ∈ [0,1]`, `g > 0`, with `X = a + a†`, the series defining
`⟨ψ_out(β)|X|ψ_out(β)⟩` and `⟨ψ_out(β)|X²|ψ_out(β)⟩` converge for every `β`, both are Lebesgue
integrable on `ℂ`, and
`V = (∫⟨X²⟩d²β)/P − ((∫⟨X⟩d²β)/P)²
  = [χ²(η(g² + χ²(4ηg⁴ + (η−1)g² + η − 2) + 2) + χ² − 2) + 1] / [((η−1)χ²+1)(χ²(ηg²+η−1)+1)]`. -/
theorem single_scissor_variance (α : ℂ) (χ η g : ℝ) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hg : 0 < g) :
    (∀ β : ℂ,
      Summable (fun n => conj (psiOut α χ η g β n) * xApply (psiOut α χ η g β) n) ∧
      Summable (fun n => ‖xApply (psiOut α χ η g β) n‖ ^ 2)) ∧
    Integrable (fun β : ℂ => xMean (psiOut α χ η g β)) ∧
    Integrable (fun β : ℂ => x2Mean (psiOut α χ η g β)) ∧
    outVariance α χ η g =
      (χ ^ 2 * (η * (g ^ 2 + χ ^ 2 * (4 * η * g ^ 4 + (η - 1) * g ^ 2 + η - 2) + 2) +
          χ ^ 2 - 2) + 1) /
        (((η - 1) * χ ^ 2 + 1) * (χ ^ 2 * (η * g ^ 2 + η - 1) + 1)) := by sorry

end DiasRalphCVRepeater
