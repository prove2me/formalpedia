-- Prove2me | Theorems.hex_c3.hex_fd.Thm_RandQLDPCGV_lemma_5_6
-- name    : RandQLDPCGV.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:21.512298+00:00
-- url     : https://prove2.me/theorems/c3fd2ae7-cef0-5f8f-91ee-70380a2523a5
-- title:
--   Lemma 5.6 — vectors with low-weight right views have low-weight left views
-- statement:
--   Let $G=(U,V,E)$ be a $\Delta$-regular bipartite multigraph with $|U|=|V|=n$ satisfying the expander mixing inequality with parameter $\lambda$, and let $0\le\tau<\alpha\le1$. Let $f:E\to M$ be edge labels (in any set with a zero) with $|\mathrm{Supp}_V(f)|\le\tau n$, such that every nonzero left view $f|_u$ has weight at least $\alpha\Delta$. Then
--   $$|\mathrm{Supp}_U(f)|\le\beta(\tau)\,n,\qquad\beta(\tau)=\frac{\lambda^2\tau}{(\alpha-\tau)^2}.$$
--
--   This is the combinatorial input for counting the low-weight stabilizers of the AEL code.
--
--   Differences from the source:
--   - generalization: an (n, λ, ∆) bipartite expander (normalized second singular value ≤ λ, Definition 5.3) → any ∆-regular bipartite multigraph satisfying the expander mixing inequality with λ; reason: the proof uses only the mixing inequality, which Definition 5.3 states every such expander satisfies
--   - generalization: f ∈ F_q^E → f : E → M for any type M with a zero; reason: only zero/nonzero of labels is used; F_q and F_q² are instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Lemma 5.6, p. 23 (PDF 25)

import Mathlib
import Definitions.hex_b2.hex_12.Def_RandQLDPCGV_AEL

namespace RandQLDPCGV

/-- Lemma 5.6 (arXiv:2610.02648v1, p. 23): let `G` be a `∆`-regular bipartite graph on `[n] ∪ [n]`
with the expander mixing property for `λ`, and `0 ≤ τ < α ≤ 1`. If `f : E → M` has
`|Supp_V(f)| ≤ τn` and every nonzero left view `f|_u` has weight at least `α∆`, then
`|Supp_U(f)| ≤ β(τ) n`, `β(τ) = λ²τ/(α − τ)²`. -/
theorem lemma_5_6 {n Δ : ℕ} {M : Type*} [Zero M] (nbr : Fin n × Fin Δ → Fin n)
    (hreg : IsRightRegular nbr) (lam : ℝ) (hmix : HasMixing nbr lam)
    (τ α : ℝ) (hτ : 0 ≤ τ) (hτα : τ < α) (hα : α ≤ 1) (f : Fin n × Fin Δ → M)
    (hV : ((rightSupp nbr f).card : ℝ) ≤ τ * n)
    (hU : ∀ u, (∃ j, f (u, j) ≠ 0) → α * Δ ≤ (leftViewWt f u : ℝ)) :
    ((leftSupp f).card : ℝ) ≤ lam ^ 2 * τ / (α - τ) ^ 2 * n := by sorry

end RandQLDPCGV
