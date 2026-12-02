-- Prove2me | Theorems.hex_ba.hex_7b.Thm_SandwichedRenyiRelativeEntropy_continuousOn_sandwichedQuasi_re_nonneg_lm
-- name    : SandwichedRenyiRelativeEntropy.continuousOn_sandwichedQuasi_re_nonneg_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:35.858906+00:00
-- url     : https://prove2.me/theorems/ba7b67f0-a6e0-5572-852e-72f8bd81c806
-- title:
--   Sandwiched Renyi Relative Entropy: continuous On sandwiched Quasi re nonneg lm
-- statement:
--   Linear-map endpoint form of continuity on the non-negative cone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L191-L208
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L191-L208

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

theorem SandwichedRenyiRelativeEntropy.continuousOn_sandwichedQuasi_re_nonneg_lm
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (Function.uncurry (fun (ρ σ : L 𝒦) =>
      (sandwichedQuasi α ρ σ).re))
      ({A : L 𝒦 | (0 : L 𝒦) ≤ A} ×ˢ {A : L 𝒦 | (0 : L 𝒦) ≤ A}) := by sorry
