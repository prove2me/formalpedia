-- Prove2me | Theorems.hex_7a.hex_0a.Thm_PolyakJuditsky_Averaging_martingale_clt_conditional
-- name    : PolyakJuditsky.Averaging.martingale_clt_conditional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:10:51.291693+00:00
-- url     : https://prove2.me/theorems/7a0a1710-2005-5474-bef4-1ee01717fa77
-- title:
--   Martingale CLT under conditional variance and conditional Lindeberg conditions
-- statement:
--   Let $(d_j)_{j\ge1}$ be a real, adapted, square-integrable martingale difference sequence, $E(d_{j+1}\mid\mathcal F_j)=0$. Assume, for a constant $\sigma^2\ge0$,
--
--   1. $\frac1n\sum_{j=1}^{n}E(d_j^2\mid\mathcal F_{j-1})\to\sigma^2$ in probability;
--   2. for every $\varepsilon>0$, $\frac1n\sum_{j=1}^{n}E\bigl(d_j^2I(|d_j|>\varepsilon\sqrt n)\mid\mathcal F_{j-1}\bigr)\to0$ in probability.
--
--   Then
--
--   $$\frac1{\sqrt n}\sum_{j=1}^{n-1}d_j\xrightarrow{D}N(0,\sigma^2).$$
--
--   This is the martingale central limit theorem of Brown (1971) (see Hall–Heyde, Corollary 3.1), with conditional Lindeberg and conditional variance conditions, as used in the proof of Theorem 1 of Polyak–Juditsky.
-- source:
--   B. M. Brown, Martingale central limit theorems, Ann. Math. Statist. 42 (1971) 59-66, Theorem 2; P. Hall, C. C. Heyde, Martingale Limit Theory and Its Application (1980), Corollary 3.1; used in B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 1, p. 847

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem martingale_clt_conditional {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ)
    (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
    (hmds : ∀ j, P[d (j + 1) | ℱ j] =ᵐ[P] 0) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hvar : TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, P[fun ω' => d (j + 1) ω' ^ 2 | ℱ j] ω)
      atTop (fun _ => σ2))
    (hlind : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω)
      atTop (fun _ => 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Ico 1 n, d j ω)
      atTop id (fun _ => P) (gaussianReal 0 σ2.toNNReal) := by sorry

end PolyakJuditsky.Averaging
