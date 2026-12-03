-- Prove2me | Theorems.hex_77.hex_54.Thm_HKOT23_BHH_registerEmbedding_conjugate
-- name    : HKOT23.BHH.registerEmbedding_conjugate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:26.012762+00:00
-- url     : https://prove2.me/theorems/77540ff6-7929-594a-8924-25ec49349c26
-- title:
--   Conjugating a register embedding by a wire permutation
-- statement:
--   Let $k,b\in\mathbb N$, let $w:\{0,\ldots,k-1\}\hookrightarrow\{0,\ldots,b-1\}$ specify selected register wires, let $\sigma$ permute the $b$ wires, and let $U\in\mathrm U(2^k)$. Write $E_w(U)$ for the register embedding and $P_\sigma$ for the induced basis permutation. Then
--   $$P_\sigma E_w(U)P_\sigma^{-1}=E_{\sigma\circ w}(U).$$
--
--   This transports embedded gates to permuted wire locations in the circuit generation proof.
-- source:
--   Local Lean source: `Solutions/HKOT23WireConjugation.lean`, lines 14–40 (module `Solutions.HKOT23WireConjugation`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.registerEmbedding_conjugate {k b : ℕ} (w : Fin k ↪ Fin b)
    (σ : Equiv.Perm (Fin b)) (U : Matrix.unitaryGroup (Qubits k) ℂ) :
    HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ)*HKOT23.BHH.registerEmbeddingHom w U*
      HKOT23.BHH.basisPermutationHom ((HKOT23.BHH.wirePermutation σ)⁻¹)=
        HKOT23.BHH.registerEmbeddingHom (w.trans σ.toEmbedding) U := by sorry
