-- Prove2me | Theorems.hex_4b.hex_96.Thm_SandwichedRenyiRelativeEntropy_jensen_haar_core
-- name    : SandwichedRenyiRelativeEntropy.jensen_haar_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:55.620361+00:00
-- url     : https://prove2.me/theorems/4b960707-8ece-5846-9685-020680b4138f
-- title:
--   Sandwiched Renyi Relative Entropy: jensen haar core
-- statement:
--   **Inner Jensen–Haar inequality (isometric Stinespring).**
--
--       For an isometry `V : ℋ →ₗ[ℂ] (𝒦 ⊗ ℋ_env)` with `V*V = I`, let
--       `E γ := traceOutRight (V γ V*)` and `τ_max := (dim ℋ_env)⁻¹ • 1`.
--       The inequality is
--
--       `Re sandwichedQuasi α ((E ρ) ⊗ τ_max) ((E σ) ⊗ τ_max)`
--       `⋚ Re sandwichedQuasi α (V ρ V*) (V σ V*)`,
--
--       with direction `≤` for `α > 1` and `≥` for `α ∈ [1/2, 1)`.
--
--       **Proof (Frank–Lieb arXiv:1306.5358, isometric variant).**
--       The non-negative Haar conjugates
--       `g_ρ u := (1_𝒦 ⊗ u) · (V ρ V*) · (1_𝒦 ⊗ u*)` may be rank-deficient.
--       The right-twirl identity identifies their averages with `(E ρ) ⊗ τ_max`;
--       unitary invariance makes `Re Q_α(g_ρ u, g_σ u)` constant.
--
--       For `α ∈ [1/2, 1)`, apply Bochner–Jensen directly to `Re Q_α`, using
--       `sandwichedQuasi_re_jointlyConcave_nonneg` and
--       `sandwichedQuasi_re_continuousOn_nonneg` on the non-negative cone.
--
--       For `α > 1`, fix `Hopt := quasiVarOpt α Pρ Pσ` at the positive-definite
--       average pair `Pρ, Pσ`, where `Re Q_α = Re quasiVar(·,·,Hopt)` is attained.
--       Use `quasiVar_re_continuousOn_nonneg` and `quasiVar_re_jointlyConvex_nonneg`
--       for this fixed optimizer, then apply
--       `GeneralizedPerspectiveFunction.JointlyConvexOn.map_integral_le`.
--       The pointwise bound `Re quasiVar(g_ρ u, g_σ u, Hopt) ≤ Re Q_α(g_ρ u, g_σ u)`
--       and unitary invariance finish the proof. This branch does not require
--       continuity of `Re Q_α` at singular `σ`, where its negative powers obstruct it.
--
--   Source: arXiv:1306.5358.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavityLinear.lean#L58-L176
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavityLinear.lean#L58-L176

import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
import Definitions.hex_09.hex_ca.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavityLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction QuasiJensenSupport
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.jensen_haar_core
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    {α : ℝ} (_hα_ge : (1 : ℝ) / 2 ≤ α) (_hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ}
    (_hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (_hσ : σ ∈ pdSetLM (ℋ := ℋ))
    (V : ℋ →ₗ[ℂ] (𝒦 ⊗[ℂ] ℋ_env))
    (_hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    (_hEρ : traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)) ∈ pdSetLM (ℋ := 𝒦))
    (_hEσ : traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)) ∈ pdSetLM (ℋ := 𝒦)) :
    ((sandwichedQuasi α
        (TensorProduct.map
          (traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)))
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))
        (TensorProduct.map
          (traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)))
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))).re -
      (sandwichedQuasi α
        ((V.comp ρ).comp (LinearMap.adjoint V))
        ((V.comp σ).comp (LinearMap.adjoint V))).re) * (α - 1) ≤ 0 := by sorry
