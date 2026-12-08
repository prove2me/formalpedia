-- Prove2me | Theorems.hex_d0.hex_32.Thm_RainsStrongConverse_corollary_7
-- name    : RainsStrongConverse.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:05.4207+00:00
-- url     : https://prove2.me/theorems/d0329332-6268-5fb2-94e6-b92fbf9ab097
-- title:
--   Corollary 7 — weak subadditivity of the Rains information, $\limsup_n\frac1nR(\mathcal N^{\otimes n})\le R(\mathcal N)$
-- statement:
--   The Rains information of every quantum channel $\mathcal N$ is weakly subadditive:
--   $$\limsup_{n\to\infty}\frac1nR(\mathcal N^{\otimes n})\ \le\ R(\mathcal N).$$
--
--   Differences from the source:
--   - encoding: the sequence (1/n) R(N^{⊗n}), n ≥ 1 → the EReal sequence (1/n) · R(N^{⊗n}) over all n ∈ ℕ; reason: the n = 0 term does not affect a limsup; same statement
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Corollary 7, p. 8

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Corollary 7 (p. 8): the Rains information is weakly subadditive,
`limsup_{n→∞} (1/n) R(N^{⊗n}) ≤ R(N)` (69). -/
theorem corollary_7 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) :
    limsup (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * rainsInfo (tensorPow N n)) atTop ≤
      rainsInfo N := by sorry

end RainsStrongConverse
