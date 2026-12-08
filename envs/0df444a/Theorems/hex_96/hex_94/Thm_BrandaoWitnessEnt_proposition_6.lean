-- Prove2me | Theorems.hex_96.hex_94.Thm_BrandaoWitnessEnt_proposition_6
-- name    : BrandaoWitnessEnt.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:14.126814+00:00
-- url     : https://prove2.me/theorems/9694868c-a311-5595-82ea-c952c63726cf
-- title:
--   Proposition 6 — $\Delta(P^+,\rho)\ge2\big(1-(1+E^{PPT}_{n:1}(\rho))/d\big)$ for $n\ge d$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^a\otimes\mathbb C^b$, $d\ge1$, and $n\ge d$ real. Let $\Delta(P^+,\rho)=\inf_\Lambda\|P^+_d-\Lambda(\rho)\|_1$ be the single distance, the infimum over trace-preserving separable channels into $\mathbb C^d\otimes\mathbb C^d$. Let $E^{PPT}_{n:1}$ be the witnessed entanglement over the decomposable witnesses $W=P+Q^{T_A}$ with $-nI\preceq W\preceq I$. Then
--   $$\Delta(P^+,\rho)\ \ge\ 2\Big(1-\frac{1+E^{PPT}_{n:1}(\rho)}{d}\Big).$$
--
--   Differences from the source:
--   - generalization: Δ(P⁺, ρ) as an infimum over LOCC protocols (Eq. (59)) → infimum over trace-preserving separable channels; reason: LOCC protocols are separable channels, so this infimum is at most the paper's, and a lower bound on it implies (62)
--   - encoding: P⁺ the maximally entangled d × d state → hypothesis 1 ≤ d; reason: ℂ^d with d ≥ 1 is a Hilbert space; d = 0 has no states
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 6, p. 11

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 6** (p. 11, Eq. (62)). For every `d ≥ 1`, every real `n ≥ d` and every density
operator `ρ` on `ℂ^a ⊗ ℂ^b`, the single distance to the `d × d` maximally entangled state over
trace-preserving separable channels satisfies `Δ(P⁺, ρ) ≥ 2(1 − (1 + E^{PPT}_{n:1}(ρ))/d)`. -/
theorem proposition_6 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (d : ℕ) (hd : 1 ≤ d) (n : ℝ) (hn : (d : ℝ) ≤ n) (ρ : Matrix (a × b) (a × b) ℂ)
    (hρ : IsDensity ρ) :
    2 * (1 - (1 + bipEPPTnm n 1 ρ) / d) ≤ singleDistance d ρ := by sorry

end BrandaoWitnessEnt
