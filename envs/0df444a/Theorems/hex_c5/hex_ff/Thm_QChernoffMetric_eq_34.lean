-- Prove2me | Theorems.hex_c5.hex_ff.Thm_QChernoffMetric_eq_34
-- name    : QChernoffMetric.eq_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:47.402234+00:00
-- url     : https://prove2.me/theorems/c5fff279-018c-5b68-a3f7-18864a2d37ce
-- title:
--   Eq. (34) — $D_{CC}\ge-\tfrac12\log F$, $D_{QC}\ge D_{CC}$, and saturation when $D_{QC}=-\tfrac12\log F$
-- statement:
--   For all $d\times d$ density matrices $\rho_0,\rho_1$: $D_{CC}(\rho_0,\rho_1)\ge-\tfrac12\log F(\rho_0,\rho_1)$; $D_{QC}(\rho_0,\rho_1)\ge D_{CC}(\rho_0,\rho_1)$; and whenever $D_{QC}(\rho_0,\rho_1)=-\tfrac12\log F(\rho_0,\rho_1)$, inequality (34) is saturated: $D_{CC}(\rho_0,\rho_1)=-\tfrac12\log F(\rho_0,\rho_1)$. Values in $[0,+\infty]$, $F$ the squared fidelity (21). Also Eq. (33): for every POVM, the classical Chernoff coefficient $\inf_s\sum_bp_0(b)^sp_1(b)^{1-s}$ is at most $\sqrt{F(p_0,p_1)}=\sum_b\sqrt{p_0(b)p_1(b)}$, and the infimum of $\sqrt{F(p_0,p_1)}$ over all POVMs is $\sqrt{F(\rho_0,\rho_1)}$.
--
--   Differences from the source:
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
--   - encoding: D_CC maximizes the exponent over all single-copy generalized measurements {E_b}_{b=1}^M (Eq. (32)) → QCC = infimum over all POVMs with any finite number M of outcomes (Σ M, POVM d M) of the classical coefficient; reason: the definition (32) itself; no restriction on M or to projective measurements
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
--   - encoding: −½ log F → negLogE(√F) = −log √F (+∞ at F = 0); reason: same value, including F = 0
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (34), p. 7

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (33)-(34)** (arXiv:0708.2343v2, p. 7). For all density matrices `ρ₀, ρ₁`:
(i) `D_CC(ρ₀, ρ₁) ≥ −½ log F(ρ₀, ρ₁)`; (ii) `D_QC(ρ₀, ρ₁) ≥ D_CC(ρ₀, ρ₁)`; (iii) whenever
`D_QC(ρ₀, ρ₁) = −½ log F(ρ₀, ρ₁)`, also `D_CC(ρ₀, ρ₁) = −½ log F(ρ₀, ρ₁)`. Values in `EReal`
(`+∞` for orthogonal supports); `−½ log F = −log √F`, `F` the squared fidelity (21).
(iv) Eq. (33): for every POVM, the classical Chernoff coefficient of `p₀, p₁` is at most the
square root of the statistical fidelity, `Σ_b √(p₀(b) p₁(b))`; and the infimum of the latter over
all POVMs is `√F(ρ₀, ρ₁)`. -/
theorem eq_34 {d : ℕ} (ρ₀ ρ₁ : Mat d) (h₀ : IsDensity ρ₀) (h₁ : IsDensity ρ₁) :
    negLogE (Real.sqrt (fid ρ₀ ρ₁)) ≤ DCC ρ₀ ρ₁ ∧
    DCC ρ₀ ρ₁ ≤ DQC ρ₀ ρ₁ ∧
    (DQC ρ₀ ρ₁ = negLogE (Real.sqrt (fid ρ₀ ρ₁)) →
      DCC ρ₀ ρ₁ = negLogE (Real.sqrt (fid ρ₀ ρ₁))) ∧
    (∀ (M : ℕ) (E : POVM d M), classicalQ (outcomeProb E ρ₀) (outcomeProb E ρ₁) ≤
      ∑ b, Real.sqrt (outcomeProb E ρ₀ b * outcomeProb E ρ₁ b)) ∧
    (⨅ E : (Σ M : ℕ, POVM d M), ∑ b, Real.sqrt (outcomeProb E.2 ρ₀ b * outcomeProb E.2 ρ₁ b)) =
      Real.sqrt (fid ρ₀ ρ₁) := by sorry

end QChernoffMetric
