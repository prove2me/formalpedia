-- Prove2me | Theorems.hex_a5.hex_42.Thm_HKOT23_BHH_skipBorrowedControl_coordinates
-- name    : HKOT23.BHH.skipBorrowedControl_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:42.07976+00:00
-- url     : https://prove2.me/theorems/a54257de-2d14-5e95-96f7-d5cd76157910
-- title:
--   Block coordinates for a gate skipping the borrowed control
-- statement:
--   Let $n\in\mathbb N$ and $V\in\mathrm U(2)$. Embed the $n$-controlled $V$ in $n+2$ wires by skipping borrowed control wire $1$, and reindex by the Barenco register equivalence. The result is block diagonal in the remaining control string $r\in\{0,1\}^n$, with block
--   $$B_r=\begin{cases}\operatorname{diag}(V,V),&r\text{ is all true},\\I_4,&\text{otherwise}.\end{cases}$$
--
--   Thus the gate acts identically in both borrowed-control sectors, as required in the exact Barenco recursion.
-- source:
--   Local Lean source: `Solutions/HKOT23BarencoRegisterCoordinates.lean`, lines 103–120 (module `Solutions.HKOT23BarencoRegisterCoordinates`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.skipBorrowedControl_coordinates (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)).val.submatrix
      (HKOT23.BHH.barencoRegisterEquiv n).symm (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun r : Qubits n =>
        if HKOT23.BHH.controlsTrue r then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ)) := by sorry
