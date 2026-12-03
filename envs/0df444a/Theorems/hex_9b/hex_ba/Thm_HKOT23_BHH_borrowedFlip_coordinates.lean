-- Prove2me | Theorems.hex_9b.hex_ba.Thm_HKOT23_BHH_borrowedFlip_coordinates
-- name    : HKOT23.BHH.borrowedFlip_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:15.503338+00:00
-- url     : https://prove2.me/theorems/9bba87a0-d47d-58eb-a092-9a4b3b463737
-- title:
--   Block coordinates for the borrowed-control flip
-- statement:
--   Fix $n\in\mathbb N$ and a register of $n+2$ qubits, with target wire $0$, borrowed control wire $1$, and remaining control string $r\in\{0,1\}^n$. Embed the $n$-controlled Pauli $X$ gate by skipping wire $0$. After reindexing by the Barenco register equivalence, its matrix is block diagonal in $r$, with block
--   $$B_r=\begin{cases}\begin{pmatrix}0&I_2\\ I_2&0\end{pmatrix},&\text{all bits of }r\text{ are true},\\ I_4,&\text{otherwise}.\end{cases}$$
--
--   The two summands in each block record the borrowed control. This verifies the actual register coordinates of the control flip used in Barenco's recursion.
-- source:
--   Local Lean source: `Solutions/HKOT23BarencoRegisterCoordinates.lean`, lines 122–142 (module `Solutions.HKOT23BarencoRegisterCoordinates`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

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

theorem HKOT23.BHH.borrowedFlip_coordinates (n : ℕ) :
    (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
      (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)).val.submatrix
      (HKOT23.BHH.barencoRegisterEquiv n).symm (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun r : Qubits n =>
        if HKOT23.BHH.controlsTrue r then Matrix.fromBlocks 0 (1:Matrix Bool Bool ℂ) 1 0
          else (1:Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ)) := by sorry
