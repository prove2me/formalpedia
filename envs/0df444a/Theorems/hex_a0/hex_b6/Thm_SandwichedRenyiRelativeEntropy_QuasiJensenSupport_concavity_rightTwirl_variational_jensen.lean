-- Prove2me | Theorems.hex_a0.hex_b6.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_concavity_rightTwirl_variational_jensen
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirl_variational_jensen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:40.975153+00:00
-- url     : https://prove2.me/theorems/a0b6afb8-b638-558f-b74d-76b37a9e9a5d
-- title:
--   Quasi Jensen Support: concavity right Twirl variational jensen
-- statement:
--   The Quasi Jensen Support construction uses the concavity right Twirl variational jensen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L774-L824
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L774-L824

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirl_variational_jensen
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    [Nontrivial 𝒦] [Nontrivial ℋ_env] [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)]
    {α : ℝ} (hα : 1 < α) (Xρ Xσ H : L (𝒦 ⊗[ℂ] ℋ_env))
    (hXρ : 0 ≤ Xρ) (hXσ : 0 ≤ Xσ) (hH : H ∈ pdSetLM) :
    Integrable (fun u => (quasiVar α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) H).re)
      (HaarUnitaryCLM.haarUnitary ℋ_env) ∧
    (quasiVar α
      (TensorProduct.map (traceOutRight Xρ)
        ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))
      (TensorProduct.map (traceOutRight Xσ)
        ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env))) H).re ≤
    ∫ u, (quasiVar α
      ((concavityRightTwirlCLM Xρ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env))
      ((concavityRightTwirlCLM Xσ.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) H).re
      ∂(HaarUnitaryCLM.haarUnitary ℋ_env) := by sorry
