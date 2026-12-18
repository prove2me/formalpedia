-- Prove2me | Theorems.hex_8a.hex_e4.Thm_RiskBasedADL_single_asset_factor_leverage_affine
-- name    : RiskBasedADL.single_asset_factor_leverage_affine
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:04.266573+00:00
-- url     : https://prove2.me/theorems/8ae4b091-a549-59b8-b941-f33f0312790e
-- title:
--   Lemma B.9 — single-asset ADL: factor leverage is an affine bijection of $x^{k_0}_i$
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, suppose $Q^k=0$ for $k\ne k_0$ and $v^{k_0}\ne0$. Then $x^k_i=0$ for all $x_i\in Y_i$ and $k\ne k_0$. For each account $i$ and $x_i\in Y_i$,
--   $$\ell^{(v)}_i(x_i)=\frac1{E_i}\sum_{k\ne k_0}v^kq^k_i+\frac{v^{k_0}}{E_i}(q^{k_0}_i-x^{k_0}_i).$$
--   The map $x^{k_0}_i\mapsto\ell^{(v)}_i(x_i)$, with the other coordinates zero, is an affine bijection of $[l^{k_0}_i,u^{k_0}_i]$ onto $[\underline\ell_i,\bar\ell_i]$. Its inverse is $x^{k_0}_i=q^{k_0}_i-(E_i\ell-\sum_{k\ne k_0}v^kq^k_i)/v^{k_0}$ for $\ell\in[\underline\ell_i,\bar\ell_i]$ (78).
--
--   Differences from the source:
--   - encoding: the map x^{k₀}_i ↦ ℓ^(v)_i(xᵢ) (other coordinates zero) → t ↦ ℓ^(v)_i(Pi.single k₀ t); reason: Pi.single k₀ t is the vector with x^{k₀} = t and zeros elsewhere
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma B.9, p. 71

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma B.9** (arXiv:2603.15963v2, Lemma B.9, p. 71). Assume `Qᵏ = 0` for `k ≠ k₀` and `v^{k₀} ≠ 0`, so
`xᵢᵏ = 0` for all `k ≠ k₀`. Then for each account `i`,
`ℓ^(v)_i(xᵢ) = (1/Eᵢ)(∑_{k ≠ k₀} vᵏ qᵢᵏ) + (v^{k₀}/Eᵢ)(qᵢ^{k₀} − xᵢ^{k₀})`, and the map
`xᵢ^{k₀} ↦ ℓ^(v)_i(xᵢ)` is an affine bijection from `[lᵢ^{k₀}, uᵢ^{k₀}]` onto `[ℓ_i, ℓ̄_i]`, with
inverse `xᵢ^{k₀} = qᵢ^{k₀} − (Eᵢ ℓ − ∑_{k ≠ k₀} vᵏ qᵢᵏ)/v^{k₀}`, `ℓ ∈ [ℓ_i, ℓ̄_i]` (78).

**Formalization Note** The vector with `xᵢ^{k₀} = t` and `xᵢᵏ = 0` for `k ≠ k₀` is
`Pi.single k₀ t`. The first conjunct is the "so `xᵢᵏ = 0`" consequence for `xᵢ ∈ Yᵢ`. Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem single_asset_factor_leverage_affine {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) (i : Fin n) :
    (∀ xi ∈ M.Y i, ∀ k, k ≠ k₀ → xi k = 0) ∧
    (∀ xi ∈ M.Y i, M.factorLev v i xi =
      1 / M.E i * (∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) +
        v k₀ / M.E i * (M.q i k₀ - xi k₀)) ∧
    Set.BijOn (fun t : ℝ => M.factorLev v i (Pi.single k₀ t)) (Set.Icc (M.lo i k₀) (M.up i k₀))
      (Set.Icc (M.levLo v i) (M.levHi v i)) ∧
    ∀ ℓ ∈ Set.Icc (M.levLo v i) (M.levHi v i),
      M.q i k₀ - (M.E i * ℓ - ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀ ∈
          Set.Icc (M.lo i k₀) (M.up i k₀) ∧
        M.factorLev v i
          (Pi.single k₀ (M.q i k₀ - (M.E i * ℓ - ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀))
          = ℓ := by sorry

end RiskBasedADL
