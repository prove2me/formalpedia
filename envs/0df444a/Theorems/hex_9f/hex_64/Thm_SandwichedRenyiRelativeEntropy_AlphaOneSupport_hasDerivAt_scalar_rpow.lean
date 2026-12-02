-- Prove2me | Theorems.hex_9f.hex_64.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_hasDerivAt_scalar_rpow
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_scalar_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.880679+00:00
-- url     : https://prove2.me/theorems/9f64d588-c7a6-5d9d-8465-6ac0d458b135
-- title:
--   Alpha One Support: has Deriv At scalar rpow
-- statement:
--   The scalar exponent derivative includes the zero eigenvalue at positive exponents.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L44-L52
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L44-L52

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_scalar_rpow {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => x ^ t) (x ^ s * Real.log x) s := by sorry
