-- Prove2me | Theorems.hex_4a.hex_62.Thm_UmegakiDPI_tr_eq_re
-- name    : UmegakiDPI.tr_eq_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:49.207285+00:00
-- url     : https://prove2.me/theorems/4a62e6ea-bd43-5e31-b2cf-17f0ce34abeb
-- title:
--   Umegaki DPI: tr eq re
-- statement:
--   Tr of a nonneg operator is real.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L455-L463
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L455-L463

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem UmegakiDPI.tr_eq_re {τ : L ℋ} (hτ : 0 ≤ τ) :
    Tr τ = ((Tr τ).re : ℂ) := by sorry
