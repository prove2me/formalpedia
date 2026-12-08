-- Prove2me | Theorems.hex_6e.hex_05.Thm_DiasRalphCVRepeater_weak_entanglement_preserving
-- name    : DiasRalphCVRepeater.weak_entanglement_preserving
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:37.654053+00:00
-- url     : https://prove2.me/theorems/6e0512da-1b09-540c-9529-a0060c1f099c
-- title:
--   Weak entanglement $\chi=0.1$ is entanglement preserving for every lossy $\eta$ (corrected: $\eta<1$)
-- statement:
--   Let $\chi=0.1$ and use the gain condition $g=1/(\eta^{1/4}\chi)$. Then for every transmission $\eta\in(0,1)$ and every coherent input $\alpha$, the excess noise $\delta=V-1$ of the output satisfies
--   $$V-1<2\sqrt\eta .$$
--   Here $V$ is the normalised variance (28); the integrands of (26) and (28) are integrable (stated as conclusions). The inequality is the sufficient entanglement-preservation criterion $\delta<2\eta_{\mathrm{eff}}$ of [17] at the effective transmission $\eta_{\mathrm{eff}}=\sqrt\eta$.
--
--   Differences from the source:
--   - reading: 'the channel is entanglement preserving' → V − 1 < 2√η, i.e. the criterion δ < 2η of [17] with δ = V − 1 (excess noise in vacuum units) and the effective transmission √η; reason: p. 4 introduces δ < 2η as the sufficient condition used as the figure of merit; Fig. 4 plots V against the effective transmission √η next to the bound
--   - correction: 'for any transmission η' (η ∈ (0,1]) → η ∈ (0,1); reason: at η = 1 the gain is g = 10, a = 1, s² = 1 and V = 3, so V − 1 = 2 = 2√η: the strict criterion holds with equality and fails as a strict inequality. The excluded case is only the lossless channel η = 1; the paper's channels are lossy (Fig. 4 shows η_eff ≤ 0.25). Numerically sup over (0,1) of V − 1 − 2√η is 0, approached only as η → 1
--   - reading: the input state (unspecified) → every coherent input α; reason: V of (29) does not depend on α
--   - reading: the variance of the output state whose excess noise is δ → V = (∫⟨X̂²⟩d²β)/P − ((∫⟨X̂⟩d²β)/P)², the normalised (28) (outVariance); reason: p. 4 speaks of the variance of the output state, i.e. of the normalised averaged heralded state; this is the value (29) (the printed (28) omits 1/P, see the correction declared on the goal single_scissor_variance and DISPROOF.md §2)
--   - reading: (24)-(25) write the NLA gain as g₁ in the amplitude and g in the displacement D(g√ηχβ₁) → one gain g in both places; reason: p. 7: the displacement is 'scaled by the gain of the NLA g₁', so g = g₁; (27) and (29) are written with g
--   - encoding: d²β, the outcome measure of the dual-homodyne measurement; ⟨ψ|ψ⟩ and ⟨X⟩, ⟨X²⟩ as expectations → Lebesgue measure (volume) on ℂ ≅ ℝ²; series ∑ₙ over Fock coefficients, with their convergence and the integrability in β stated as conclusions; reason: the paper's normalisation ∫|β⟩⟨β|d²β/… uses d²β = d(Re β)d(Im β); the convergence and integrability clauses only exclude the junk values of tsum and the Bochner integral, the paper takes them for granted
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Weak entanglement chi = 0.1 is entanglement preserving for any eta (p. 4, unlabelled), p. 4

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output

open MeasureTheory

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, p. 4: with the weakly entangled resource `χ = 0.1` and the gain condition
`g = 1/(η^{1/4}χ)`, for every transmission `η ∈ (0,1)` and every coherent input `α`, the excess
noise `δ = V − 1` of the output (variance (28), normalised) satisfies `δ < 2 η_eff` with
`η_eff = √η`, the sufficient entanglement-preservation criterion of [17]; the integrands of (26)
and (28) are integrable, so `V` is the genuine variance. -/
theorem weak_entanglement_preserving (α : ℂ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun β : ℂ => normSq (psiOut α 0.1 η (1 / (η ^ ((1 : ℝ) / 4) * 0.1)) β)) ∧
    Integrable (fun β : ℂ => xMean (psiOut α 0.1 η (1 / (η ^ ((1 : ℝ) / 4) * 0.1)) β)) ∧
    Integrable (fun β : ℂ => x2Mean (psiOut α 0.1 η (1 / (η ^ ((1 : ℝ) / 4) * 0.1)) β)) ∧
    outVariance α 0.1 η (1 / (η ^ ((1 : ℝ) / 4) * 0.1)) - 1 < 2 * Real.sqrt η := by sorry

end DiasRalphCVRepeater
