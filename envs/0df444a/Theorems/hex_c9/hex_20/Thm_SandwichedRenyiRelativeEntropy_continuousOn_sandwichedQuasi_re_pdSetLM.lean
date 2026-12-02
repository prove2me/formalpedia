-- Prove2me | Theorems.hex_c9.hex_20.Thm_SandwichedRenyiRelativeEntropy_continuousOn_sandwichedQuasi_re_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.continuousOn_sandwichedQuasi_re_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:30:50.892848+00:00
-- url     : https://prove2.me/theorems/c920daf1-2763-58ed-a134-6731a8e3dff1
-- title:
--   Sandwiched Renyi Relative Entropy: continuous On sandwiched Quasi re pd Set LM
-- statement:
--   The real part of `sandwichedQuasi` is jointly continuous on `pdSet × pdSet`.
--       Built from continuity of `CFC.rpow` (via `ContinuousOn.cfc_nnreal_of_mem_nhdsSet`),
--       continuity of multiplication, and continuity of `Tr`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L267-L305
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L267-L305

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.continuousOn_sandwichedQuasi_re_pdSetLM
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux] (α : ℝ) :
    ContinuousOn (Function.uncurry (fun (ρ σ : B ℋ_aux) =>
      (sandwichedQuasi α
        (ρ : L ℋ_aux)
        (σ : L ℋ_aux)).re))
      (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) := by sorry
