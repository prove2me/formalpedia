-- Prove2me | Theorems.hex_6b.hex_a5.Thm_RainsStrongConverse_lemma_3
-- name    : RainsStrongConverse.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:13.990092+00:00
-- url     : https://prove2.me/theorems/6ba5f3fa-6066-5f58-9f3a-bd71986cf1b8
-- title:
--   Lemma 3 — monotonicity of $\widetilde R_\alpha(\mathcal N)$ in $\alpha$ and $\lim_{\alpha\to1^+}\widetilde R_\alpha(\mathcal N)=R(\mathcal N)$
-- statement:
--   For every channel $\mathcal N$ and all $\alpha>\beta>1$,
--   $$\widetilde R_\alpha(\mathcal N)\ \ge\ \widetilde R_\beta(\mathcal N)\ \ge\ R(\mathcal N)\qquad(41),\qquad\qquad\lim_{\alpha\to1^+}\widetilde R_\alpha(\mathcal N)=R(\mathcal N)\qquad(42).$$
--
--   Differences from the source:
--   - encoding: lim_{α→1+} → convergence along the right neighbourhood filter of 1 in EReal; reason: Lean convention for a one-sided limit; same statement
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Lemma 3, p. 6

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Lemma 3 (p. 6): for every channel `N` and `α > β > 1`,
`R̃_α(N) ≥ R̃_β(N) ≥ R(N)` (41), and `lim_{α→1+} R̃_α(N) = R(N)` (42). -/
theorem lemma_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) :
    (∀ α β : ℝ, 1 < β → β < α →
        rainsInfo N ≤ renyiRainsInfo β N ∧ renyiRainsInfo β N ≤ renyiRainsInfo α N) ∧
      Tendsto (fun α : ℝ => renyiRainsInfo α N) (𝓝[>] 1) (𝓝 (rainsInfo N)) := by sorry

end RainsStrongConverse
