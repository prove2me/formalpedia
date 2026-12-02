-- Prove2me | Theorems.hex_c5.hex_1c.Thm_SandwichedRenyiRelativeEntropy_tendsto_continuousLinearMap_of_apply_orthonormalBasis
-- name    : SandwichedRenyiRelativeEntropy.tendsto_continuousLinearMap_of_apply_orthonormalBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.500245+00:00
-- url     : https://prove2.me/theorems/c51cfad4-02ae-5254-9ab7-9409430a3867
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto continuous Linear Map of apply orthonormal Basis
-- statement:
--   Convergence on every vector of an orthonormal basis implies convergence of
--   continuous endomorphisms in finite dimension.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L266-L286
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L266-L286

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

theorem SandwichedRenyiRelativeEntropy.tendsto_continuousLinearMap_of_apply_orthonormalBasis
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ)
    {X : Type*} {l : Filter X}
    (T : X → B ℋ)
    (T₀ : B ℋ)
    (hT : ∀ i,
      Filter.Tendsto
        (fun x => T x (b i))
        l
        (nhds (T₀ (b i)))) :
    Filter.Tendsto T l (nhds T₀) := by sorry
