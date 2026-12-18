-- Prove2me | Theorems.hex_69.hex_85.Thm_RiskBasedADL_cvar_kkt_leverage_characterization
-- name    : RiskBasedADL.cvar_kkt_leverage_characterization
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:52.928719+00:00
-- url     : https://prove2.me/theorems/6985ac29-d87a-5ea1-80e2-3aa8dcb7c1ce
-- title:
--   Corollary A.16 — the CVaR optimality conditions in leverage, via $v_\beta$
-- statement:
--   Under Assumptions 2.1–2.3 and $\beta\in(0,1)$, let $v_\beta(\ell)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T-p_\tau>p_\tau\max\{\ell_\beta^{-1},\ell^{-1}\}\}]$, with $(+\infty)^{-1}=0$ and $0^{-1}=+\infty$. A point $x^\star\in X$ solves (9) iff some $\theta^\star\in\mathbb R$ satisfies, for each $i$:
--   - $0<x^\star_i<q_i\Rightarrow v_\beta(\ell_i(x^\star_i))=\theta^\star$;
--   - $x^\star_i=0\Rightarrow v_\beta(\ell_i(0))\le\theta^\star$;
--   - $x^\star_i=q_i\Rightarrow v_\beta(\ell_i(q_i))\ge\theta^\star$.
--
--   Moreover, every such $\theta^\star$ satisfies $\theta^\star\ge0$, and $\theta^\star=0$ if $x^\star_i=q_i$ for some $i$.
--
--   Differences from the source:
--   - encoding: "Moreover, θ⋆ ≥ 0 …" → stated for every x⋆ ∈ X and every θ⋆ satisfying the three implications; reason: as on p. 57, it follows from feasibility and the three implications
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Corollary A.16, p. 56

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open MeasureTheory

namespace RiskBasedADL

/-- **Corollary A.16** (arXiv:2603.15963v2, Corollary A.16, pp. 56–57). Under Assumptions 2.1–2.3 a point
`x⋆ ∈ X` solves (9) iff there is `θ⋆ ∈ ℝ` with, for each `i`,
`0 < x⋆ᵢ < qᵢ ⟹ v_β(ℓᵢ(x⋆ᵢ)) = θ⋆`, `x⋆ᵢ = 0 ⟹ v_β(ℓᵢ(0)) ≤ θ⋆`,
`x⋆ᵢ = qᵢ ⟹ v_β(ℓᵢ(qᵢ)) ≥ θ⋆`. Moreover `θ⋆ ≥ 0`, and if `x⋆ᵢ = qᵢ` for some `i` then
`θ⋆ = 0`. Here `v_β(ℓ) = E[(p_T − pτ) 1{p_T − pτ > pτ max{ℓ_β⁻¹, ℓ⁻¹}}]` with
`(+∞)⁻¹ = 0`, `0⁻¹ = +∞`, and `β ∈ (0, 1)`. -/
theorem cvar_kkt_leverage_characterization {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) :
    (∀ x ∈ M.feasible, M.SolvesCVaR P pT β x ↔ ∃ θ : ℝ, M.CVaRKKTLev P pT β x θ) ∧
    (∀ x ∈ M.feasible, ∀ θ : ℝ, M.CVaRKKTLev P pT β x θ →
      0 ≤ θ ∧ ((∃ i, x i = M.q i) → θ = 0)) := by sorry

end RiskBasedADL
