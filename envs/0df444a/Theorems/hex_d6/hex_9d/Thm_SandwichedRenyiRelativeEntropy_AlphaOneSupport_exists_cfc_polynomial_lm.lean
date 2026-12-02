-- Prove2me | Theorems.hex_d6.hex_9d.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_exists_cfc_polynomial_lm
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.exists_cfc_polynomial_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:16.873158+00:00
-- url     : https://prove2.me/theorems/d69dd548-c08b-5a98-a149-716eba86f7bb
-- title:
--   Alpha One Support: exists cfc polynomial lm
-- statement:
--   Finite ambient spectral interpolation replaces CFC by a real polynomial.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L58-L70
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L58-L70

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.exists_cfc_polynomial_lm {A : L H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    ∃ q : Polynomial ℝ, (∀ r ∈ spectrum ℝ A, q.eval r = f r) ∧
      cfc f A = Polynomial.aeval A q := by sorry
