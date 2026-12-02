-- Prove2me | Theorems.hex_84.hex_63.Thm_SandwichedRenyiRelativeEntropy_continuousWithinAt_sandwichedRenyiDiv_of_lt_one
-- name    : SandwichedRenyiRelativeEntropy.continuousWithinAt_sandwichedRenyiDiv_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.662751+00:00
-- url     : https://prove2.me/theorems/84633a3d-ce12-5862-a6d0-d56f1c4d66f9
-- title:
--   Sandwiched Renyi Relative Entropy: continuous Within At sandwiched Renyi Div of lt one
-- statement:
--   **Joint continuity (within the non-negative cone) of `sandwichedRenyiDiv` for `α < 1`**
--       at a point `(ρ₀, σ₀)` with `Q_α ≠ 0` and `Tr ρ₀ ≠ 0`. Used to pass both the
--       `λ → 0⁺` (channel) and `ε → 0⁺` (perturbation) limits.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L231-L253
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L231-L253

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.continuousWithinAt_sandwichedRenyiDiv_of_lt_one
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ₀ σ₀ : L ℋ}
    (hρ₀ : 0 ≤ ρ₀) (hσ₀ : 0 ≤ σ₀)
    (hQ : (sandwichedQuasi α ρ₀ σ₀).re ≠ 0)
    (hTr : (Tr ρ₀).re ≠ 0) :
    ContinuousWithinAt (fun p : L ℋ × L ℋ =>
      sandwichedRenyiDiv α p.1 p.2)
      ({A : L ℋ | 0 ≤ A} ×ˢ {A : L ℋ | 0 ≤ A}) (ρ₀, σ₀) := by sorry
