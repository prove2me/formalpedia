-- Prove2me | Theorems.hex_95.hex_23.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_concavity_rightTwirlCLM_symm
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirlCLM_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:32.904187+00:00
-- url     : https://prove2.me/theorems/952345b5-8681-5240-b94d-02cc8cba60a4
-- title:
--   Quasi Jensen Support: concavity right Twirl CLM symm
-- statement:
--   The Quasi Jensen Support construction uses the concavity right Twirl CLM symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L571-L603
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L571-L603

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

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirlCLM_symm
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    (X : L (𝒦 ⊗[ℂ] ℋ_env)) (u : unitary (B ℋ_env)) :
    ((concavityRightTwirlCLM X.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) =
      TensorProduct.map (LinearMap.id (M := 𝒦))
          (((concavityUnitaryEquiv (ℋ := ℋ_env)).symm u : unitary (L ℋ_env)) : L ℋ_env)
            * X *
        TensorProduct.map (LinearMap.id (M := 𝒦))
          (star (((concavityUnitaryEquiv (ℋ := ℋ_env)).symm u :
            unitary (L ℋ_env)) : L ℋ_env)) := by sorry
