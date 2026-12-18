-- Prove2me | Theorems.hex_a5.hex_a3.Thm_RiskBasedADL_gbm_account_cvar
-- name    : RiskBasedADL.gbm_account_cvar
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:17.328457+00:00
-- url     : https://prove2.me/theorems/a5a38cef-f0c2-5e0b-a545-235b1a9f1059
-- title:
--   Lemma A.21 — per-account CVaR under GBM; lognormal call formula
-- statement:
--   Under the GBM model (52) with $\sigma>0$, $\Delta>0$ and $\beta\in(0,1)$, fix $i$ and $x\in[0,q_i)$, and let $p_\beta$ be given by (53). Then $\mathrm{CVaR}_\beta(\sigma_i(x,p_T))=\mathbb E[\sigma_i(x,p_T)\mid p_T\ge p_\beta]$. Moreover:
--   1. If $p^{(z)}_i(x)\le p_\beta$, then $\mathrm{CVaR}_\beta(\sigma_i(x,p_T))=(q_i-x)(\mu_{\rm tail}-p^{(z)}_i(x))$ (56). Equivalently, it equals $q_i(\mu_{\rm tail}-p^{(e)}_i)+x(p_\tau-\mu_{\rm tail})-m_i$ (57).
--   2. If $p^{(z)}_i(x)\ge p_\beta$, then $\mathrm{CVaR}_\beta(\sigma_i(x,p_T))=\frac{q_i-x}{1-\beta}\mathbb E[(p_T-p^{(z)}_i(x))_+]$ (58).
--   3. For every $K>0$, $\mathbb E[(p_T-K)_+]=p_\tau e^{\mu\Delta}\Phi(d_1(K))-K\Phi(d_2(K))$ (59), with $d_1,d_2$ as in (60).
--
--   Assumptions 2.1–2.2 are the standing assumptions.
--
--   Differences from the source:
--   - encoding: E[Y | p_T ≥ p_β] → E[Y 1{p_T ≥ p_β}] / P(p_T ≥ p_β); reason: the elementary conditional expectation given an event of positive probability
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.21, p. 59

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions
import Definitions.hex_52.hex_e0.Def_RiskBasedADL_GBM

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.21** (Per-account CVaR under GBM; arXiv:2603.15963v2, Lemma A.21, pp. 59–60). Under (52) with
`σ > 0`, `∆ > 0`, `β ∈ (0, 1)`, fix `i` and `x ∈ [0, qᵢ)`, and let `p_β` be given by (53). Then
`CVaR_β(σᵢ(x, p_T)) = E[σᵢ(x, p_T) | p_T ≥ p_β]`, and: (i) if `p^(z)_i(x) ≤ p_β`, then
`CVaR_β(σᵢ(x, p_T)) = (qᵢ − x)(µ_tail − p^(z)_i(x))` (56), equivalently
`= qᵢ(µ_tail − p^(e)_i) + x(pτ − µ_tail) − mᵢ` (57); (ii) if `p^(z)_i(x) ≥ p_β`, then
`CVaR_β(σᵢ(x, p_T)) = ((qᵢ − x)/(1 − β)) E[(p_T − p^(z)_i(x))₊]` (58). Moreover, for every `K > 0`,
`E[(p_T − K)₊] = pτ e^{µ∆} Φ(d₁(K)) − K Φ(d₂(K))` (59) with `d₁, d₂` as in (60).

**Formalization Note** `E[Y | p_T ≥ p_β]` is `E[Y 1{p_T ≥ p_β}]/P(p_T ≥ p_β)`; `µ_tail` is as in
Lemma A.20. Since `x < qᵢ`, `p^(z)_i(x)` is the finite formula `pzR`. The GBM price uses the
model's `pτ`; Assumptions 2.1–2.2 are the standing assumptions of Section 2. -/
theorem gbm_account_cvar {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (pT Z : Ω → ℝ) (mu σ Δ β : ℝ) (hσ : 0 < σ) (hΔ : 0 < Δ) (hβ : β ∈ Set.Ioo 0 1)
    (hgbm : IsGBM P pT Z M.pτ mu σ Δ) (i : Fin n) (x : ℝ) (hx : x ∈ Set.Ico 0 (M.q i)) :
    CVaR P (fun ω => M.shortfall i x (pT ω)) β =
        condExpOn P (fun ω => M.shortfall i x (pT ω))
          {ω | gbmPBeta M.pτ mu σ Δ β ≤ pT ω} ∧
      (M.pzR i x ≤ gbmPBeta M.pτ mu σ Δ β →
        CVaR P (fun ω => M.shortfall i x (pT ω)) β =
            (M.q i - x) * (tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β - M.pzR i x) ∧
          CVaR P (fun ω => M.shortfall i x (pT ω)) β =
            M.q i * (tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β - M.pe i) +
              x * (M.pτ - tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β) - M.m i) ∧
      (gbmPBeta M.pτ mu σ Δ β ≤ M.pzR i x →
        CVaR P (fun ω => M.shortfall i x (pT ω)) β =
          (M.q i - x) / (1 - β) * ∫ ω, max (pT ω - M.pzR i x) 0 ∂P) ∧
      ∀ K : ℝ, 0 < K → ∫ ω, max (pT ω - K) 0 ∂P =
        M.pτ * Real.exp (mu * Δ) * stdNormalCdf (bsD1 M.pτ mu σ Δ K) -
          K * stdNormalCdf (bsD2 M.pτ mu σ Δ K) := by sorry

end RiskBasedADL
