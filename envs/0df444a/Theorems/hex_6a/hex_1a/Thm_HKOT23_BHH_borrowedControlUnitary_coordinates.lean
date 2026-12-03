-- Prove2me | Theorems.hex_6a.hex_1a.Thm_HKOT23_BHH_borrowedControlUnitary_coordinates
-- name    : HKOT23.BHH.borrowedControlUnitary_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:23.082164+00:00
-- url     : https://prove2.me/theorems/6a1a7074-a9c4-5999-93e4-a7dfb73d55a1
-- title:
--   Block coordinates for the borrowed-control gate
-- statement:
--   Let $n\in\mathbb N$ and $V\in\mathrm U(2)$. The operator $B=\operatorname{borrowedControlUnitary}(n,V)$ acts on $n+2$ qubits with target wire zero and borrowed control wire one. Let $e=\operatorname{barencoRegisterEquiv}(n)$ identify the computational basis with $\{0,1\}^n\times(\{0,1\}\sqcup\{0,1\})$, separating the other controls, borrowed control, and target. Its reindexed matrix is
--   $$B[e^{-1},e^{-1}]=\bigoplus_{a\in\{0,1\}^n}\begin{pmatrix}I_2&0\\0&V\end{pmatrix}.$$
--
--   This verifies that the actual embedded controlled gate has precisely the block form used in Barenco's register recursion.
-- source:
--   Local proved source: [Solutions/HKOT23BarencoRegisterCoordinates.lean, lines 68–84](/home/krivi/internship/lean/Solutions/HKOT23BarencoRegisterCoordinates.lean:68) (source module Solutions.HKOT23BarencoRegisterCoordinates). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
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

theorem HKOT23.BHH.borrowedControlUnitary_coordinates (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.borrowedControlUnitary n V).val.submatrix (HKOT23.BHH.barencoRegisterEquiv n).symm
      (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun _ : Qubits n => Matrix.fromBlocks (1:Matrix Bool Bool ℂ) 0 0 V.val) := by sorry
