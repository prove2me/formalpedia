-- Prove2me | Theorems.hex_d7.hex_6d.Thm_DynThreshRD_discount_constant_asymptotics
-- name    : DynThreshRD.discount_constant_asymptotics
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:39.132046+00:00
-- url     : https://prove2.me/theorems/d76d7639-3c62-5f2a-b283-017a1321cc9d
-- title:
--   Lemma D.3 — asymptotics of the variance constant C_2(γ, T)
-- statement:
--   For T ∈ ℕ and γ ∈ [0, 1], with C_1(γ, T) = ∑_{t=0}^T γ^t and C_2(γ, T) = ∑_{t=0}^T γ^{2t} C_1(γ, T - t)^2 / C_1(γ, T)^2: (1) for fixed T, C_2(γ, T) → (T+1)^{-2} ∑_{j=1}^{T+1} j^2 = (T+2)(2T+3)/(6(T+1)) as γ ↑ 1; for sequences γ_T ∈ [0, 1] and T → ∞: (2) if T(1 - γ_T) → 0 then C_2(γ_T, T) ~ T/3; (3) if T(1 - γ_T) → λ ∈ (0, ∞) then C_2(γ_T, T) ~ T J(λ), with J(λ) = ∫_0^1 e^{-2λu}(1 - e^{-λ(1-u)})^2/(1 - e^{-λ})^2 du = (1 - e^{-λ})^{-2}((1 - e^{-2λ})/(2λ) - 2e^{-λ}(1 - e^{-λ})/λ + e^{-2λ}); (4) if T(1 - γ_T) → ∞ then C_2(γ_T, T) ~ (1 - γ_T^2)^{-1}; and J(λ) → 1/3 as λ ↓ 0.
--
--   Differences from the source:
--   - encoding: a_T ~ b_T; 'J is right-continuous at λ = 0 with J(0) = 1/3'; lim_{γ↑1} → a_T / b_T → 1 (for item 4, C_2 (1 - γ_T^2) → 1); J defined for λ > 0 with J(λ) → 1/3 as λ ↓ 0; the limit along 𝓝[<] 1; reason: the source's meaning; the remark that item 2 matches item 3 at λ = 0 is this limit
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma D.3, p. 65

import Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants

set_option autoImplicit false

open MeasureTheory Filter Finset
open scoped Topology

namespace DynThreshRD

/-- Lemma D.3, Ghosh and Wager, arXiv:2512.15244v2, p. 65: for `T ∈ ℕ` and `γ ∈ [0, 1]`,
(1) `lim_{γ↑1} C_2(γ, T) = (T+1)^{-2} ∑_{j=1}^{T+1} j^2 = (T+2)(2T+3)/(6(T+1))`;
(2) if `T → ∞` and `T(1 - γ_T) → 0` then `C_2(γ_T, T) ~ T/3`;
(3) if `T(1 - γ_T) → λ ∈ (0, ∞)` then `C_2(γ_T, T) ~ T J(λ)`, with the closed form of `J(λ)`;
(4) if `T(1 - γ_T) → ∞` then `C_2(γ_T, T) ~ (1 - γ_T^2)^{-1}`;
(5) `J(λ) → 1/3` as `λ ↓ 0`. -/
theorem discount_constant_asymptotics :
    (∀ T : ℕ,
      Tendsto (fun γ : ℝ => C2 γ (T : ℕ∞)) (𝓝[<] 1)
        (𝓝 ((1 / ((T : ℝ) + 1) ^ 2) * ∑ j ∈ Icc 1 (T + 1), ((j : ℕ) : ℝ) ^ 2)) ∧
      (1 / ((T : ℝ) + 1) ^ 2) * ∑ j ∈ Icc 1 (T + 1), ((j : ℕ) : ℝ) ^ 2 =
        ((T : ℝ) + 2) * (2 * (T : ℝ) + 3) / (6 * ((T : ℝ) + 1))) ∧
    (∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop (𝓝 0) →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) / ((T : ℝ) / 3)) atTop (𝓝 1)) ∧
    (∀ l : ℝ, 0 < l → ∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop (𝓝 l) →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) / ((T : ℝ) * Jfun l)) atTop (𝓝 1)) ∧
    (∀ l : ℝ, 0 < l →
      Jfun l = (1 - Real.exp (-l)) ^ (-2 : ℤ) *
        ((1 - Real.exp (-2 * l)) / (2 * l) - 2 * Real.exp (-l) * (1 - Real.exp (-l)) / l +
          Real.exp (-2 * l))) ∧
    (∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop atTop →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) * (1 - g T ^ 2)) atTop (𝓝 1)) ∧
    Tendsto Jfun (𝓝[>] 0) (𝓝 (1 / 3)) := by sorry

end DynThreshRD
