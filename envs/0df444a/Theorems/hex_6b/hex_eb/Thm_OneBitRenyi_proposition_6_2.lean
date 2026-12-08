-- Prove2me | Theorems.hex_6b.hex_eb.Thm_OneBitRenyi_proposition_6_2
-- name    : OneBitRenyi.proposition_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:52.537591+00:00
-- url     : https://prove2.me/theorems/6bebaf09-fca0-5dc9-9012-999b807e5faf
-- title:
--   Proposition 6.2 — random transfer of the all-order gap and exact Bell rank $M_{r,K}$ in the Haar-orthogonal model
-- statement:
--   Fix $r,d\ge2$, $K=2rd$, let $\pi_N$ be the Haar-orthogonal tensor representation (5), $\Phi_N=\Phi_{\pi_N}$, and let $C>\Gamma_{r,d}$. Then, as $N\to\infty$, $P[\Gamma_K((\pi_N(s))_{s\in S})\le C]\to1$ (82) and $P[\operatorname{rank}Z_{\Phi_N}=M_{r,K}]\to1$ (83). Consequently
--
--   $$
--   P\Big[\inf_{p\in[0,\infty]}\Delta^\Omega_p(\Phi_N)\ge\delta_{r,K,C}\text{ and }\operatorname{rank}Z_{\Phi_N}=M_{r,K}\Big]\to1.\qquad(84)
--   $$
--
--   Differences from the source:
--   - encoding: $\Pr[\cdot]$ in the Haar-orthogonal model → the outer measure of the event under `haarModel r d N` (product of normalized Haar measures on `O(N)`); reason: no measurability side condition; equals the probability for the measurable events of the paper
--   - encoding: $c\le\inf_{p\in[0,\infty]}\Delta^\Omega_p$ → `∀ p : ℝ≥0∞, c ≤ bellGap p Φ`; reason: equivalent; no infimum default can carry the bound
--   - encoding: $\pi_N$ of (5) as a representation of $G_{r,d}$ → `piN ω g` with entries $\prod_j\rho_j(g_j)_{x_j,y_j}$ on $(\mathbb R^N)^{\otimes r}$ indexed by `Fin r → Fin N`; reason: the homomorphic extension of (5); only the branch matrices enter $\Phi_N$
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Proposition 6.2, p. 24

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular
import Definitions.hex_bb.hex_13.Def_OneBitRenyi_Haar

open Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Proposition 6.2** (random transfer of the all-order gap and exact Bell rank),
arXiv:2609.18747v1, p. 24. Fix `r, d ≥ 2`, let `π_N` be the Haar-orthogonal tensor representation
(5), `Φ_N = Φ_{π_N}`, and let `C > Γ_{r,d}`. Then `P[Γ_K((π_N(s))_{s ∈ S}) ≤ C] → 1` (82),
`P[rank Z_{Φ_N} = M_{r,K}] → 1` (83), and
`P[inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_N) ≥ δ_{r,K,C} and rank Z_{Φ_N} = M_{r,K}] → 1` (84), as `N → ∞`
(probabilities are outer measures under the product Haar law). -/
theorem proposition_6_2 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) (C : ℝ) (hC : GammaRD r d < C) :
    let K : ℝ := 2 * r * d
    Tendsto (fun N => haarModel r d N
      {ω | GammaK (fun s : S r d => cplx (piN ω s)) ≤ C}) atTop (𝓝 1) ∧
    Tendsto (fun N => haarModel r d N
      {ω | ((Zmat (chanRep (S r d) (piN ω))).rank : ℝ) = Mrk r K}) atTop (𝓝 1) ∧
    Tendsto (fun N => haarModel r d N
      {ω | (∀ p : ℝ≥0∞, deltaCert r K C ≤ bellGap p (chanRep (S r d) (piN ω))) ∧
        ((Zmat (chanRep (S r d) (piN ω))).rank : ℝ) = Mrk r K}) atTop (𝓝 1) := by sorry

end OneBitRenyi
