-- Prove2me | Theorems.hex_7d.hex_bc.Thm_BrandaoWitnessEnt_proposition_7
-- name    : BrandaoWitnessEnt.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:28.428336+00:00
-- url     : https://prove2.me/theorems/7dbcac9f-2a9b-5cd3-9256-20c03ebdc6bb
-- title:
--   Proposition 7 (corrected: $\ge$ and $n\ge D$) — lower bound on $d_{\min}$ of a two-group split by $(E^{PPT}_{n:1})^1$
-- statement:
--   Let $\rho$ be a density operator shared by $k$ parties and $1<m<k$. Group the parties into $1..m$ and $m+1..k$, let $\rho^{1..m:(m+1)..k}$ be the resulting bipartite state, and let $D$ be the smaller of the two group dimensions. For every real $n\ge D$,
--   $$d_{\min}(\rho^{1..m:(m+1)..k})\ \ge\ \frac{2D}{D+1}\Big(1-\frac{1+(E^{PPT}_{n:1})^1(\rho)}{D}\Big),$$
--   where $d_{\min}=\frac{D}{D+1}\Delta(P^+_D,\cdot)$ (Eq. (64)) and $(E^{PPT}_{n:1})^1$ is the witnessed entanglement of the $k$-party split over the fully separable decomposable witnesses of Eq. (6) ($W=P+\sum_lQ_l^{T_l}$) with $-nI\preceq W\preceq I$.
--
--   Differences from the source:
--   - correction: d_min(ρ^{1..m:(m+1)..k}) ≤ (2D/(D + 1))(1 − (1 + (E^{PPT}_{n:1})^1(ρ))/D) → ≥; reason: (64) gives d_min = (D/(D + 1))Δ and Proposition 6 gives Δ ≥ 2(1 − (1 + E)/D), so the derivation yields ≥; Sec. X announces "lower bounds to the teleportation distance". With ≤ the claim is not what the derivation gives
--   - correction: no condition on n in (66) → hypothesis n ≥ D; reason: (65) carries n ≥ d, inherited from Proposition 6, and (66) drops it. Without it the corrected bound fails: for ρ = P⁺_D across the split, padded with product states, and n < D − 1, d_min = 0 < (2D/(D + 1))(1 − (1 + n)/D). Excluded cases: n < D
--   - generalization: teleportation protocols by LOCC (Eqs. (59), (64)) → Δ as an infimum over trace-preserving separable channels across the two groups; reason: this infimum is at most the LOCC one, so the lower bound implies the paper's
--   - reading: d_min(ρ) of Eq. (63)-(64) → d_min := (D/(D + 1))·Δ(P⁺_D, ·) (Eq. (64) as the definition); reason: Eq. (64) is a result quoted from [6]; the operational form (63) is not formalized
--   - encoding: parties 1..m and m + 1..k → Lean indices l < m and l ≥ m (0-based); reason: the same groups
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 7, p. 11

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 7** (p. 11, Eq. (66)), corrected (`≥` and `n ≥ D`). Let `ρ` be a density
operator of `k` parties and `1 < m < k`; group the parties `1..m` and `m+1..k` and let `D` be the
smaller group dimension. For every real `n ≥ D`,
`d_min(ρ^{1..m:(m+1)..k}) ≥ (2D/(D + 1))(1 − (1 + (E^{PPT}_{n:1})^1(ρ))/D)`, where
`(E^{PPT}_{n:1})^1` uses the decomposable witnesses of Eq. (6) of the `k`-party split. -/
theorem proposition_7 {k : ℕ} (d : Fin k → ℕ) (m : ℕ) (hm1 : 1 < m) (hmk : m < k) (n : ℝ)
    (hn : (splitDim d m : ℝ) ≤ n) (ρ : Op d) (hρ : IsDensity ρ) :
    (2 * (splitDim d m : ℝ) / (splitDim d m + 1)) *
        (1 - (1 + EPPTnm 1 n 1 ρ) / splitDim d m) ≤
      dmin (splitDim d m) (splitState d m ρ) := by sorry

end BrandaoWitnessEnt
