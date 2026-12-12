-- Prove2me | Theorems.hex_8f.hex_aa.Thm_EntanglementCost_nearly_maximal
-- name    : EntanglementCost.nearly_maximal
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-12T21:27:15.558728+00:00
-- url     : https://prove2.me/theorems/8faafef2-60b3-53b5-acd2-6ac899c61a2b
-- title:
--   Entanglement cost is extensively nonadditive
-- statement:
--   Let $E_C$ denote the entanglement cost of a finite-dimensional bipartite state. We use its expression as the regularized entanglement of formation. Write $E_C^{(1),0}$ for the exact cost of one copy in whole Bell pairs. If $\mathrm{SN}$ is the least possible maximum Schmidt rank in a finite pure-state decomposition, the two quantities are
--
--   $$
--   E_C(\gamma)=\inf_{n\ge 1}\frac{E_F(\gamma^{\otimes n})}{n},
--   \qquad E_C^{(1),0}(\gamma)=\left\lceil\log_2\mathrm{SN}(\gamma)\right\rceil .
--   $$
--
--   Here $E_F$ is the infimum of the mean entropy in bits of Alice's marginal over all such decompositions. In a product of two bipartite states, Alice holds both of her registers and Bob holds both of his.
--
--   There are constants $c>0$ and $K\in\mathbb N$ and two families of states $\rho_b,\sigma_b$ indexed by the even integers $b\ge 6$ with the following properties. Each state is an orthogonal projection of rank $2^{5b}$ divided by its rank. Its total Hilbert space dimension is at most $2^{Kb}$, and its entanglement cost lies between $cb$ and $Kb$. For every such $b$,
--
--   $$
--   0\le E_C^{(1),0}(\rho_b\otimes\sigma_b)-E_C(\sigma_b)
--   <6+\log_2 3<7.585 .
--   $$
--
--   For these same families, as $b$ tends to infinity through even integers,
--
--   $$
--   \frac{E_C(\rho_b)+E_C(\sigma_b)-E_C^{(1),0}(\rho_b\otimes\sigma_b)}
--   {\min\{E_C(\rho_b),E_C(\sigma_b)\}}\longrightarrow 1 .
--   $$
--
--   Thus exact joint preparation saves almost the entire cost of the less expensive state. Since ordinary cost is bounded above by exact one-copy cost, the saving for ordinary cost also grows at least linearly in $b$.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, p. 2, Theorem 1, Eqs. (1)–(3). Proof on p. 6 and Appendix A, pp. 13–19.

import Definitions.hex_11.hex_ff.Def_ECStates

open EntanglementCost Nonadditivity Filter Topology

theorem EntanglementCost.nearly_maximal :
    ∃ (ρ σ : ℕ → PairState) (K : ℕ) (c : ℝ), 0 < c ∧
    (∀ k : ℕ,
      let b := 2 * k + 6
      IsFlat (ρ k).state (2 ^ (5 * b)) ∧ IsFlat (σ k).state (2 ^ (5 * b)) ∧
      (ρ k).dim ≤ 2 ^ (K * b) ∧ (σ k).dim ≤ 2 ^ (K * b) ∧
      c * b ≤ cost (ρ k).state ∧ cost (ρ k).state ≤ (K : ℝ) * b ∧
      c * b ≤ cost (σ k).state ∧ cost (σ k).state ≤ (K : ℝ) * b ∧
      0 ≤ (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state ∧
      (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state <
        6 + Scalar.log2 3 ∧ 6 + Scalar.log2 3 < (7585 : ℝ) / 1000) ∧
    Tendsto (fun k => (cost (ρ k).state + cost (σ k).state -
      (oneShot (joint (ρ k).state (σ k).state) : ℝ)) /
        min (cost (ρ k).state) (cost (σ k).state)) atTop (𝓝 1) := by sorry
