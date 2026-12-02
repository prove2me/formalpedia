-- Prove2me | Theorems.hex_90.hex_7d.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_tensor
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:29.491871+00:00
-- url     : https://prove2.me/theorems/907d2168-7d33-5e94-99ed-7a0a51ca9f4f
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div tensor
-- statement:
--   Tensor additivity of sandwichedRenyiDiv:
--       D_α(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D_α(ρ₁ ‖ σ₁) + D_α(ρ₂ ‖ σ₂).
--
--   The real-valued version is defined for all PSD inputs, but agreement with the standard
--   finite-valued divergence for `α > 1` requires `supp ρ ⊆ supp σ`.
--   For example, for `α = 2`, `ρ = I₂/2`, and `σ = diag(1,0)`, we have `Q = 1/4` and
--   `D = log(1/4)`, but the NN version `sandwichedRenyiDivNN` is `⊤` because support
--   inclusion fails.
--
--   Source: arXiv:1306.3142v4, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L715-L742
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L715-L742

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tensor (α : ℝ) (ρ₁ σ₁ : L ℋ₁) (ρ₂ σ₂ : L ℋ₂)
    (hρ₁ : 0 ≤ ρ₁) (hσ₁ : 0 ≤ σ₁) (hρ₂ : 0 ≤ ρ₂) (hσ₂ : 0 ≤ σ₂)
    (hQ₁ : (sandwichedQuasi α ρ₁ σ₁).re ≠ 0)
    (hQ₂ : (sandwichedQuasi α ρ₂ σ₂).re ≠ 0)
    (hT₁ : (Tr ρ₁).re ≠ 0) (hT₂ : (Tr ρ₂).re ≠ 0) :
    sandwichedRenyiDiv α (TensorProduct.map ρ₁ ρ₂ : L (ℋ₁ ⊗[ℂ] ℋ₂))
        (TensorProduct.map σ₁ σ₂) =
      sandwichedRenyiDiv α ρ₁ σ₁ + sandwichedRenyiDiv α ρ₂ σ₂ := by sorry
