-- Prove2me | Theorems.hex_78.hex_c1.Thm_VonNeumann_faithful_mix_trace_one
-- name    : VonNeumann.faithful_mix_trace_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:32.50315+00:00
-- url     : https://prove2.me/theorems/78c1db0d-26ae-5803-a440-44c1aa24c5f1
-- title:
--   Von Neumann: faithful mix trace one
-- statement:
--   A normalized identity mixture has trace one when its identity
--   coefficient is normalized by the dimension.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L217-L232
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L217-L232

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem VonNeumann.faithful_mix_trace_one {ρ : L ℋ}
    (hTr : Tr ρ = 1) {c : ℝ}
    (hc_dim : c * (Module.finrank ℂ ℋ : ℝ) = 1) (lam : ℝ) :
    Tr (((1 - lam : ℝ) : ℂ) • ρ +
      ((lam * c : ℝ) : ℂ) • 1) = 1 := by sorry
