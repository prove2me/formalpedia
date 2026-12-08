-- Prove2me | Theorems.hex_8f.hex_73.Thm_EisertEntQIT_Asymptotic_proposition_2_14
-- name    : EisertEntQIT.Asymptotic.proposition_2_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:21.451274+00:00
-- url     : https://prove2.me/theorems/8f7365b5-a654-5a6b-9659-318f5502b470
-- title:
--   Proposition 2.14 (corrected: $\sigma_a=\pi_a/\mathrm{tr}\,\pi_a$) — $B_R^\infty(\sigma_a)\le B_R(\sigma_a^{\otimes n})/n$ for all $n$; $B_R(\sigma_a^{\otimes 40})/40=0.73697$ (rounded)
-- statement:
--   Let $\mathcal H=\mathbb C^3\otimes\mathbb C^3$ and $\sigma_a=\pi_a/\operatorname{tr}[\pi_a]$ the state proportional to the projector on the antisymmetric subspace. Then
--
--   1. $B_R^\infty(\sigma_a)\le B_R(\sigma_a^{\otimes n})/n$ for every $n\ge1$, where $B_R^\infty(\sigma_a)=\limsup_{n\to\infty}B_R(\sigma_a^{\otimes n})/n$;
--   2. in particular $B_R^\infty(\sigma_a)\le B_R(\sigma_a^{\otimes40})/40$, and $B_R(\sigma_a^{\otimes40})/40=0.73697$ to five decimal places:
--   $$0.736965\le B_R(\sigma_a^{\otimes40})/40\le0.736975.\qquad(2.91)$$
--
--   The cut on $\mathcal H^{\otimes n}$ is Alice's $n$ systems versus Bob's.
--
--   Differences from the source:
--   - correction: σ_a = π_a/tr[σ_a] → sigmaAnti 3 = π_a/tr[π_a] (Eq. (2.63)); reason: typo: π_a/tr[σ_a] is circular; the proposition itself says “the state that is proportional to the projector on the antisymmetric subspace of H as defined above”, i.e. (2.63); excluded cases: none
--   - reading: B_R(σ_a^{⊗40})/40 = 0.73697 → 40·0.736965 ≤ B_R(σ_a^{⊗40}) ≤ 40·0.736975; reason: 0.73697 is the five-digit rounding of a numerically (simplex) computed optimum (p. 37, footnote 10); an exact rational LP over the constraints (2.79) gives B_R(σ_a^{⊗40})/40 = 0.7369655942…, inside the interval
--   - encoding: n ∈ ℕ (n = 1, 2, …); B_R(·)/n; lim sup → 1 ≤ n; ((1/n : ℝ) : EReal) · B_R(·); Filter.limsup in EReal (regRelEntPPT); reason: same values; B_R is finite and nonnegative on states
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; base 2 as on p. 12
--   - encoding: min over P(H^{⊗n}) → infimum (⨅) in EReal; reason: the book's minima are attained (compact feasible sets, lower semicontinuous S), so minimum and infimum coincide; the feasible sets are nonempty on states (they contain tr_B σ ⊗ tr_A σ, resp. the maximally mixed state), so the empty-set value +∞ does not occur
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.14, p. 37–38

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures
import Definitions.hex_e8.hex_49.Def_EisertEntQIT_Asymptotic_Werner

namespace EisertEntQIT.Asymptotic

/-- **Proposition 2.14** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.14, pp. 37–38, PDF 47–48), with `σ_a = π_a / tr[π_a]`
(Eq. (2.63); the printed `π_a / tr[σ_a]` is a typo) and the printed value `0.73697` read as a
five-digit rounding.

On `H = ℂ³ ⊗ ℂ³`: (1) `B_R^∞(σ_a) ≤ B_R(σ_a^{⊗n})/n` for every `n ≥ 1`; (2) in particular for
`n = 40`, `B_R(σ_a^{⊗40})/40 = 0.73697` to five decimal places, i.e.
`0.736965 ≤ B_R(σ_a^{⊗40})/40 ≤ 0.736975` (2.91). -/
theorem proposition_2_14 :
    (∀ n : ℕ, 1 ≤ n →
      regRelEntPPT (sigmaAnti 3) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntPPT (nCopy n (sigmaAnti 3))) ∧
    (((40 * 0.736965 : ℝ)) : EReal) ≤ EisertEntQIT.ModifiedREE.relEntPPT (nCopy 40 (sigmaAnti 3)) ∧
    EisertEntQIT.ModifiedREE.relEntPPT (nCopy 40 (sigmaAnti 3)) ≤ (((40 * 0.736975 : ℝ)) : EReal) := by sorry

end EisertEntQIT.Asymptotic
