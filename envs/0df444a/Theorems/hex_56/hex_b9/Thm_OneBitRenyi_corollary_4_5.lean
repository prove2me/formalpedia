-- Prove2me | Theorems.hex_56.hex_b9.Thm_OneBitRenyi_corollary_4_5
-- name    : OneBitRenyi.corollary_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:38.69696+00:00
-- url     : https://prove2.me/theorems/56b90443-e35e-5641-a3b6-29fa8036d4ba
-- title:
--   Corollary 4.5 — exact quotient for $G_{r,d}$: $\operatorname{rank}Z\le M_{r,K}$, $\dim\ker U^*$, $H_p(Z)\le H_p(q_{r,K})\le\log M_{r,K}$ and the values (46)
-- statement:
--   For every real orthogonal representation $\pi$ of $G_{r,d}$ ($r,d\ge2$, $K=2rd$):
--
--   * $\operatorname{rank}Z_{\Phi_\pi}=\operatorname{rank}R_\pi\le M_{r,K}$ and $\dim\ker U^*=\frac{r-1}{2r}K^2+K-1$ (44).
--   * $H_p(Z_{\Phi_\pi})\le H_p(q_{r,K})\le\log M_{r,K}$ for every $p\in[0,\infty]$ (45).
--   * $H_0(q_{r,K})=\log M_{r,K}$, $H_1(q_{r,K})=2\log K-\frac{\log K}{K}-\frac{r-1}{r}\log2$ and $H_\infty(q_{r,K})=\log K$ (46).
--
--   Differences from the source:
--   - encoding: input dimension $m$ → `0 < m`; reason: the Bell vector (6) and $\mathcal D(\mathbb C^m)$ need $m\ge1$; excludes only the undefined case $m=0$
--   - encoding: $q_{r,K}$ as a vector with repetitions → a list of reals indexed by its positions, counts $2r(r-1)d^2$ and $2rd(2d-1)$; reason: these equal $(r-1)K^2/(2r)$ and $K^2/r-K$ at $K=2rd$
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Corollary 4.5, p. 15

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Corollary 4.5** (exact quotient and Bell entropy bounds), arXiv:2609.18747v1, p. 15. With
`q_{r,K} = (1/K, (2/K²)^{×(r−1)K²/(2r)}, (1/K²)^{×(K²/r−K)})` (43), for every real orthogonal
representation `π` of `G_{r,d}`: `rank Z_{Φ_π} = rank R_π ≤ M_{r,K}`,
`dim ker U* = ((r−1)/(2r))K² + K − 1` (44), and `H_p(Z_{Φ_π}) ≤ H_p(q_{r,K}) ≤ log M_{r,K}` for
every `p ∈ [0, ∞]` (45). Moreover `H_0(q_{r,K}) = log M_{r,K}`,
`H_1(q_{r,K}) = 2 log K − (log K)/K − ((r−1)/r) log 2`, `H_∞(q_{r,K}) = log K` (46). -/
theorem corollary_4_5 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let K : ℝ := 2 * r * d
    (∀ m : ℕ, 0 < m → ∀ π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ,
      let W : G r d → Matrix (Fin m) (Fin m) ℝ := fun g => (π g).1
      let Z := Zmat (chanRep (S r d) W)
      Z.rank = (Rmat (S r d) W).rank ∧
      ((Rmat (S r d) W).rank : ℝ) ≤ Mrk r K ∧
      (Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Umat (S r d))ᴴ)) : ℝ) =
        (r - 1) / (2 * r) * K ^ 2 + K - 1 ∧
      ∀ p : ℝ≥0∞, renyi p Z ≤ renyiProb p (qrK r d) ∧ renyiProb p (qrK r d) ≤ Real.log (Mrk r K)) ∧
    renyiProb 0 (qrK r d) = Real.log (Mrk r K) ∧
    renyiProb 1 (qrK r d) = 2 * Real.log K - Real.log K / K - (r - 1) / r * Real.log 2 ∧
    renyiProb ⊤ (qrK r d) = Real.log K := by sorry

end OneBitRenyi
