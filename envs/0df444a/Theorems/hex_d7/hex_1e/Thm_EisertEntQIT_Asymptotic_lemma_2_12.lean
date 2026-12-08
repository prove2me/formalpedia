-- Prove2me | Theorems.hex_d7.hex_1e.Thm_EisertEntQIT_Asymptotic_lemma_2_12
-- name    : EisertEntQIT.Asymptotic.lemma_2_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:11.671134+00:00
-- url     : https://prove2.me/theorems/d71e894d-cd4e-5f85-8df7-e04addb84c61
-- title:
--   Lemma 2.12 (corrected: normalization of $\rho_n$ in (2.73)) — the optimal PPT state for $\sigma^{\otimes n}$ can be taken symmetric: $B_R(\sigma^{\otimes n})=S(\sigma^{\otimes n}\|\rho_n)$
-- statement:
--   Let $\mathcal H=\mathbb C^3\otimes\mathbb C^3$, $\lambda\in[0,1]$, $\sigma=\lambda\sigma_s+(1-\lambda)\sigma_a$ and $n\ge1$. Then there is a probability distribution $p_0,\dots,p_n$ such that the state
--   $$\rho_n=\sum_{k=0}^n\frac{p_k}{\binom nk}\sum_{S\subseteq\{1,\dots,n\},\,|S|=k}\ \bigotimes_{i=1}^n\sigma_{(i)}\qquad(\sigma_{(i)}=\sigma_a\text{ for }i\in S,\ \sigma_s\text{ otherwise})$$
--   is a PPT state of $\mathcal H^{\otimes n}$ (cut: Alice's $n$ systems versus Bob's) and
--   $$B_R(\sigma^{\otimes n})=S(\sigma^{\otimes n}\|\rho_n).\qquad(2.72)$$
--
--   Differences from the source:
--   - correction: ρ_n = ∑_k p_k/C(n,k) ∑_{π∈S_n} (π⊗π)(σ_a^{⊗k}σ_s^{⊗(n−k)})(π⊗π) (2.73), called a state ρ_n ∈ P(H) → symCandidate: ρ_n = ∑_k p_k/C(n,k) ∑_{|S|=k} ⊗_i σ_(i), the sum over the C(n,k) placements (= ∑_k p_k/n! ∑_{π∈S_n} (π⊗π)(·)(π⊗π)†); reason: as printed, the sum over all n! permutations counts each placement k!(n−k)! times, so tr ρ_n = ∑_k p_k k!(n−k)! ≠ 1 for n ≥ 2 (counterexample n = 2, p = (1,0,0): ρ_2 = 2σ_s⊗σ_s, trace 2), contradicting “the state ρ_n”; the factor 1/C(n,k) is exactly the normalization of a sum over the C(n,k) placements, and the conjugation needs (π⊗π)† for n ≥ 3; excluded cases: none (n = 1 is unchanged)
--   - reading: ρ_n ∈ P(H); σ = λσ_s + (1−λ)σ_a; “to be specific, let H = ℂ³⊗ℂ³” (p. 34) → IsPPT on H^{⊗n} = (Fin n → Fin 3) × (Fin n → Fin 3); 0 ≤ λ ≤ 1; N = 3; reason: ρ_n is an operator on H^{⊗n}, so P(H) means the PPT states of H^{⊗n} for the cut of §2.2.5; λ is a mixing weight; the section fixes ℂ³⊗ℂ³ before the lemma (p. 34)
--   - encoding: n = 1, 2, … arbitrary (p. 35) → n : ℕ with 1 ≤ n; reason: same range
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; base 2 as on p. 12
--   - encoding: min over P(H^{⊗n}) → infimum (⨅) in EReal; reason: the book's minima are attained (compact feasible sets, lower semicontinuous S), so minimum and infimum coincide; the feasible sets are nonempty on states (they contain tr_B σ ⊗ tr_A σ, resp. the maximally mixed state), so the empty-set value +∞ does not occur
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.12, p. 36

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures
import Definitions.hex_e8.hex_49.Def_EisertEntQIT_Asymptotic_Werner

namespace EisertEntQIT.Asymptotic

open WildeQIT WildeQIT.QMemory

/-- **Lemma 2.12** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Lemma 2.12, p. 36, PDF 46), corrected normalization of (2.73).

On `H = ℂ³ ⊗ ℂ³`, let `σ = λσ_s + (1 − λ)σ_a` with `λ ∈ [0, 1]` and `n ≥ 1`. Then there is a
probability distribution `p_0, …, p_n` such that the symmetric state
`ρ_n = ∑_k (p_k / C(n,k)) ∑_{|S| = k} ⊗_i σ_{(i)}` (`σ_a` on the copies in `S`, `σ_s` elsewhere) is
a PPT state of `H^{⊗n}` (cut: Alice's `n` systems versus Bob's) and
`B_R(σ^{⊗n}) = S(σ^{⊗n}‖ρ_n)` (2.72). -/
theorem lemma_2_12 (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : Fin (n + 1) → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      EisertEntQIT.ModifiedREE.IsPPT (symCandidate 3 n p) ∧
      EisertEntQIT.ModifiedREE.relEntPPT (nCopy n (werner 3 lam)) = qRelEntropy (nCopy n (werner 3 lam)) (symCandidate 3 n p) := by sorry

end EisertEntQIT.Asymptotic
