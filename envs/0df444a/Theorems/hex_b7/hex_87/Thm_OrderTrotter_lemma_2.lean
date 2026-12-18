-- Prove2me | Theorems.hex_b7.hex_87.Thm_OrderTrotter_lemma_2
-- name    : OrderTrotter.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:10.942476+00:00
-- url     : https://prove2.me/theorems/b787caac-57fa-5903-bc08-d2aa047df328
-- title:
--   Lemma 2 (corrected: durations $\delta_{\pi'(j)}$ on the right): if $c(\pi)=c(\pi')$ the single-stage products agree and $S^{(p)}_\pi=S^{(p)}_{\pi'}$
-- statement:
--   For the nearest-neighbour chain with Hermitian local terms and permutations $\pi,\pi'\in S_n$ with $c(\pi)=c(\pi')$:
--   $$\prod_{j=1}^n\exp(iH_{\pi(j)}\delta_{\pi(j)})=\prod_{j=1}^n\exp(iH_{\pi'(j)}\delta_{\pi'(j)})$$
--   for every assignment of real durations $\delta_1,\dots,\delta_n$ to the term labels, and $S^{(p)}_\pi(\tau)=S^{(p)}_{\pi'}(\tau)$ for every Suzuki-Trotter formula (every even $p\ge2$) and every $\tau$.
--
--   Differences from the source:
--   - correction: right-hand product ∏ exp(iH_{π′(j)} δ_{π(j)}) → ∏ exp(iH_{π′(j)} δ_{π′(j)}); reason: durations belong to term labels (Eqs. (8), (11), (13)); as printed it is false: n = 3, π = (1,3,2), π′ = (3,1,2) both have c = 10, and the printed sides are e^{iH_1δ_1}e^{iH_3δ_3}e^{iH_2δ_2} vs e^{iH_3δ_1}e^{iH_1δ_3}e^{iH_2δ_2}, which differ when δ_1 ≠ δ_3 for generic H_1, H_3 (DISPROOF.md)
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: τ > 0 (Definitions 5-6) / τ ≥ 0 → every real τ; reason: the identity holds for every real τ; restricting to τ ≥ 0 gives the source statement
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 2, p. 5

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 2 (arXiv:2610.03672v1, p. 5), with the durations of the right-hand product attached to
its own labels (`δ_{π′(j)}`; printed `δ_{π(j)}`). For the nearest-neighbour chain with Hermitian
local terms and `π, π′ ∈ S_n` with `c(π) = c(π′)`:
`∏_{j=1}^{n} exp(i H_{π(j)} δ_{π(j)}) = ∏_{j=1}^{n} exp(i H_{π′(j)} δ_{π′(j)})` for every
`δ : {1, …, n} → ℝ`, and `S^{(p)}_π(τ) = S^{(p)}_{π′}(τ)` for every Suzuki-Trotter formula
(every even `p ≥ 2`) and every `τ`. -/
theorem lemma_2 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (π π' : Equiv.Perm (Fin n)) (hc : pattern π = pattern π') :
    (∀ δ : ℕ → ℝ,
      ((seq π).map fun j => evol (term n h j) (-(δ j))).prod =
        ((seq π').map fun j => evol (term n h j) (-(δ j))).prod) ∧
    ∀ p : ℕ, Even p → 2 ≤ p → ∀ τ : ℝ,
      suzuki (term n h) p π τ = suzuki (term n h) p π' τ := by sorry

end OrderTrotter
