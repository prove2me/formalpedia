-- Prove2me | Theorems.hex_c8.hex_fe.Thm_HaagDuality2D_lemma_B_2_6
-- name    : HaagDuality2D.lemma_B_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:33.685068+00:00
-- url     : https://prove2.me/theorems/c8fe3bd6-dc04-5c9e-830f-5107d0736013
-- title:
--   Lemma B.2.6 — $\jmath$ through the Haar integral of $A^*$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra, $\hat h\in A^*$ the Haar integral of the dual, $g_L,g_R$ the factors of the canonical grouplike element, and $\jmath\in A$ the dual analogue of the element $\hat\jmath$ of Lemma B.2.5 (that is, $\jmath=\langle\hat\imath,1_{(2)}\rangle1_{(1)}$ with $\hat\imath\in A^*$ the dual analogue of the index element). Then
--   $$\jmath=\langle\hat h,(g_L^{-2})_{(1)}\rangle\,(g_L^{-2})_{(2)}=\langle\hat h,(g_R^{-2})_{(2)}\rangle\,(g_R^{-2})_{(1)}.$$
--
--   This expresses $\jmath$, needed in $\xi_L=\imath^{1/2}\jmath^{1/2}g_L$, through the Haar integral of $A^*$.
--
--   Differences from the source:
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 66, Lemma B.2.6

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma B.2.6: `ȷ = ⟨ĥ, (g_L^{-2})₍₁₎⟩ (g_L^{-2})₍₂₎ = ⟨ĥ, (g_R^{-2})₍₂₎⟩ (g_R^{-2})₍₁₎`. -/
theorem lemma_B_2_6 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) :
    P.jA = slotL (P.pair P.hhat) (P.hA.comul (P.gL ^ (-2 : ℝ))) ∧
    P.jA = slotR (P.pair P.hhat) (P.hA.comul (P.gR ^ (-2 : ℝ))) := by sorry

end HaagDuality2D
