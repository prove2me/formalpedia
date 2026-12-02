-- Prove2me | Theorems.hex_7b.hex_22.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_jensen_haar_concave_clm
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.jensen_haar_concave_clm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:36.040843+00:00
-- url     : https://prove2.me/theorems/7b2220a4-b6ee-595a-9fc9-601b3467059f
-- title:
--   Quasi Jensen Support: jensen haar concave clm
-- statement:
--   The Quasi Jensen Support construction uses the jensen haar concave clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L826-L852
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L826-L852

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

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.jensen_haar_concave_clm
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    [Nontrivial (𝒦 ⊗[ℂ] ℋ_env)]
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_lt : α < 1)
    (Xρ Xσ : L (𝒦 ⊗[ℂ] ℋ_env))
    (hXρ_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Xρ)
    (hXσ_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Xσ) :
    ((sandwichedQuasi α
        (TensorProduct.map (traceOutRight Xρ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))
        (TensorProduct.map (traceOutRight Xσ)
          ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)))).re -
      (sandwichedQuasi α Xρ Xσ).re) * (α - 1) ≤ 0 := by sorry
