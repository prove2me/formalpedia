-- Prove2me | Theorems.hex_bf.hex_68.Thm_SandwichedRenyiRelativeEntropy_tendsto_sandwichedRenyiDiv_of_supportLE
-- name    : SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_of_supportLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:53.455173+00:00
-- url     : https://prove2.me/theorems/bf68f2ce-38e0-53e8-a218-cde385c6d755
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto sandwiched Renyi Div of support LE
-- statement:
--   **Boundary-continuity** of `sandwichedRenyiDiv` for non-negative `ρ, σ` with `SupportLE
--     ρ σ`,
--       `α > 1`, and `ρ ≠ 0`.
--
--       Derived from `sandwichedQuasi_tendsto_of_suppLE` (continuity of the quasi-relative
--       entropy under `SupportLE`), continuity of `Tr`, and continuity of `log`. Under `ρ ≠ 0` the
--       denominator `(Tr ρ).re > 0` (`trace_re_pos_of_ne_zero`) and, under `SupportLE`, the numerator
--       `Q_α(ρ‖σ).re ≠ 0` (`sandwichedQuasi_re_ne_zero_of_suppLE`), so the limiting quotient is a
--       continuity point of `log`.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L860-L899
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L860-L899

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

theorem SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_of_supportLE
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ)
    (hρ0 : ρ ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ => sandwichedRenyiDiv α
        (ρ + (ε : ℂ) • (1 : L ℋ))
        (σ + (ε : ℂ) • (1 : L ℋ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sandwichedRenyiDiv α ρ σ)) := by sorry
