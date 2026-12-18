-- Prove2me | Theorems.hex_c2.hex_d4.Thm_StationaryBipMatching_claim_2_8
-- name    : StationaryBipMatching.claim_2_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:41.557123+00:00
-- url     : https://prove2.me/theorems/c2d45858-855c-5d22-a40e-7ff7da1a8134
-- title:
--   Claim 2.8 — tail of Algorithm 1's gain under the independent chains
-- statement:
--   Let $x$ be an optimal solution of (TLPon), $\pi^{\rm ind}$ a stationary distribution of $Q^{\rm ind}$, $j$ an online type and $w>0$. Then $\Pr_{Q\sim\pi^{\rm ind}}[\mathrm{ALG}(j,Q)\ge w]=\mathbb E[\min(1,R_j(w))]$, where $\mathrm{ALG}(j,Q)$ is the reward Algorithm 1 collects from an arrival of $j$ in state $Q$ (random through pivotal sampling) and $R_j(w)=\sum_{i:r_{i,j}\ge w}p_{i,j}\mathrm{Pois}(x_{i,a}/\mu_i)$ with independent Poisson variables.
--
--   Differences from the source:
--   - reading: ALG(j,Q), defined as the expected instantaneous gain (p. 6) → the realized reward of the match, random through pivotal sampling's uniforms; reason: Pr[ALG(j,Q) ≥ w] is only meaningful for the realized reward, and the proof computes that probability
--   - reading: for every j ∈ J → for every j and every w > 0; reason: R_j(w) is defined for w > 0 (p. 8)
--   - reading: π^ind → any stationary probability mass function of Q^ind; reason: Corollary 2.7 shows it is unique
--   - reading: x, the optimal (TLPon) solution Algorithm 1 solves for → any optimal (TLPon) solution x passed as a hypothesis; reason: Algorithm 1 uses whichever optimal solution its LP solve returns
--   - reading: sort by decreasing r_{i,j}; match to a proposing node of maximum reward → ties broken by type index then arrival order; the first proposer in that order; reason: the paper leaves ties unspecified; every tie rule gives the same reward
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.8, p. 8

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Claim 2.8** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.8, p. 8). For every `j ∈ J` (and every `w > 0`),
`Pr_{Q∼π^ind}[ALG(j,Q) ≥ w] = E[min(1, R_j(w))]`.

Formalization Note: here `ALG(j,Q)` is the realized reward of lines 4–6 of Algorithm 1 (over
pivotal sampling's uniforms), so the left side is `Σ_q π^ind(q) · Pr_u[reward ≥ w]`; `w > 0` is
the range on which `R_j(w)` is defined (p. 8). `π^ind` is any stationary distribution of `Q^ind`;
`x` is an optimal (TLPon) solution. -/
theorem claim_2_8 {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x)
    (π : (Fin m → ℕ) → ℝ) (hπ : IsStationaryPMF (M.indSystem (M.pOn x)) π) (j : Fin k) (w : ℝ)
    (hw : 0 < w) :
    ∑' q, ENNReal.ofReal (π q) * uniformLaw {u | w ≤ M.proposalReward (M.pOn x) j q u} =
      ENNReal.ofReal (M.expMinR x j w) := by sorry

end StationaryBipMatching
