-- Prove2me | Theorems.hex_c0.hex_92.Thm_DiasRalphCVRepeater_fig4_operating_points
-- name    : DiasRalphCVRepeater.fig4_operating_points
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:38.103274+00:00
-- url     : https://prove2.me/theorems/c092b777-d1a8-580c-ba01-99c6774e5c46
-- title:
--   Fig. 4 operating points: $P=0.06$ at $\chi=0.7$ and $P=0.001$ at $\chi=0.1$
-- statement:
--   Let $\eta=0.01$ (a loss channel of $1\%$ transmission) and use the gain condition $g=1/(\eta^{1/4}\chi)$, so that the effective transmission is $\sqrt\eta=10\%$. Then for every coherent input $\alpha$, the integrand $\langle\psi_{out}(\beta)|\psi_{out}(\beta)\rangle$ of (26) is integrable at both operating points, and the success probability (26) satisfies
--   $$0.055\le P<0.065\ \text{ at }\chi=0.7,\qquad 0.00095\le P<0.0015\ \text{ at }\chi=0.1,$$
--   that is, $P=0.06$ and $P=0.001$ to one significant figure. The exact values are $0.05525\ldots$ and $0.0010998\ldots$.
--
--   Differences from the source:
--   - reading: 'success probability P = 0.06' and 'P = 0.001' → 0.055 ≤ P < 0.065 and 0.00095 ≤ P < 0.0015; reason: the printed values are one-significant-figure roundings; equality would be false (exact 0.05525…, 0.0010998…)
--   - reading: 'take an initial loss channel of 1% and improve it to effectively 10%' → η = 0.01 and g = 1/(η^{1/4}χ), the gain condition (3) giving effective transmission √η = 0.1; reason: Fig. 4 caption: the protocol takes direct transmission η to effective transmission √η
--   - reading: the input state of the Fig. 4 points (unspecified) → every coherent input α; reason: P of (26)-(27) does not depend on α
--   - reading: (24)-(25) write the NLA gain as g₁ in the amplitude and g in the displacement D(g√ηχβ₁) → one gain g in both places; reason: p. 7: the displacement is 'scaled by the gain of the NLA g₁', so g = g₁; (27) and (29) are written with g
--   - encoding: d²β, the outcome measure of the dual-homodyne measurement; ⟨ψ|ψ⟩ and ⟨X⟩, ⟨X²⟩ as expectations → Lebesgue measure (volume) on ℂ ≅ ℝ²; series ∑ₙ over Fock coefficients, with their convergence and the integrability in β stated as conclusions; reason: the paper's normalisation ∫|β⟩⟨β|d²β/… uses d²β = d(Re β)d(Im β); the convergence and integrability clauses only exclude the junk values of tsum and the Bochner integral, the paper takes them for granted
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Fig. 4 operating points: P = 0.06 and P = 0.001 (p. 4, unlabelled), p. 4

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output

open MeasureTheory

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, p. 4 (Fig. 4): with `η = 0.01` and the gain condition `g = 1/(η^{1/4}χ)`
(effective transmission `√η = 0.1`), for every coherent input `α` the success probability (26)
is `0.06` to one significant figure at `χ = 0.7` and `0.001` at `χ = 0.1` (the integrand of (26) is
integrable in both cases). -/
theorem fig4_operating_points (α : ℂ) :
    Integrable (fun β : ℂ =>
      normSq (psiOut α 0.7 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.7)) β)) ∧
    Integrable (fun β : ℂ =>
      normSq (psiOut α 0.1 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.1)) β)) ∧
    (0.055 ≤ successProb α 0.7 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.7)) ∧
      successProb α 0.7 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.7)) < 0.065) ∧
    (0.00095 ≤ successProb α 0.1 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.1)) ∧
      successProb α 0.1 0.01 (1 / ((0.01 : ℝ) ^ ((1 : ℝ) / 4) * 0.1)) < 0.0015) := by sorry

end DiasRalphCVRepeater
