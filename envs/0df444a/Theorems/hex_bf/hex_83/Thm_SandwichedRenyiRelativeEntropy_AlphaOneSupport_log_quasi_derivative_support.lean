-- Prove2me | Theorems.hex_bf.hex_83.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_log_quasi_derivative_support
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_quasi_derivative_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:57.428747+00:00
-- url     : https://prove2.me/theorems/bf831d53-9949-5816-8a98-c5a82f307bba
-- title:
--   Alpha One Support: log quasi derivative support
-- statement:
--   Use `quasi_derivative_psd_pd`, `compression_domain`, and `compression_invariance`
--   to differentiate the logarithm; the trace is positive.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportLimit.lean#L13-L36
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportLimit.lean#L13-L36

import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_quasi_derivative_support {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    HasDerivAt (fun α => Real.log (sandwichedQuasi α ρ σ).re)
      (umegakiNorm ρ σ) 1 := by sorry
