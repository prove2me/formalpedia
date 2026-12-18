-- Prove2me | Theorems.hex_b4.hex_fc.Thm_RiskBasedADL_tail_exposure_strict_mono
-- name    : RiskBasedADL.tail_exposure_strict_mono
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:41.093426+00:00
-- url     : https://prove2.me/theorems/b4fcfd23-b227-58ff-a2b2-e43a729fbfdc
-- title:
--   Lemma A.2 — $v(\cdot)$ is strictly increasing on $[0,\max_i\ell_i(0)]$
-- statement:
--   Under Assumptions 2.1–2.3, the marginal expected shortfall exposure $v(\ell)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T-p_\tau\ge p_\tau\ell^{-1}\}]$, with $v(0)=0$, is strictly increasing on $[0,\max_i\ell_i(0)]$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.2, p. 40

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.2** (arXiv:2603.15963v2, Lemma A.2, p. 40). `v(·)` is strictly increasing on `[0, maxᵢ ℓᵢ(0)]`, where
`v(ℓ) = E[(p_T − pτ) 1{p_T − pτ ≥ pτ ℓ⁻¹}]` and `v(0) = 0` (eq. (41)). Assumptions 2.1–2.3 are
the standing assumptions of Section A.1. -/
theorem tail_exposure_strict_mono {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) :
    StrictMonoOn (M.vFun P pT) (Set.Icc 0 M.maxLev0) := by sorry

end RiskBasedADL
