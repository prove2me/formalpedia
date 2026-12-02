-- Prove2me | Theorems.hex_86.hex_47.Thm_HKOT23_tpe_born_contraction
-- name    : HKOT23.tpe_born_contraction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:08.105258+00:00
-- url     : https://prove2.me/theorems/8647a46f-3124-5fd3-987b-9dd42e844e3c
-- title:
--   Born-test contraction of a moment-operator error
-- statement:
--   Let $d,k\in\mathbb N$, let $u\in\mathbb C^d$ be a unit vector, and let $a,b:\{0,\ldots,k-1\}\to\{0,\ldots,d-1\}$ specify row and column words. Let $T,H$ be continuous complex-linear operators on the Euclidean coefficient space indexed by $\operatorname{MomentIndex}(d,k)$, and assume $\|T-H\|\le\lambda$ for $\lambda\in\mathbb R$. Let $q=\operatorname{tpeColumnInput}(d,k)$ be the sum of the $d$ constant-column coordinate vectors and let $w=\operatorname{tpeBornTest}(u,a,b)$ be the Born-weighted test tensor. Then
--   $$|\langle w,(T-H)q\rangle|\le\sqrt d\,\lambda.$$
--
--   This converts tensor-product-expander operator error into the scalar Born-moment error used in measurement comparison.
-- source:
--   Local proved source: [Solutions/HKOT23TPEContraction.lean, lines 35–54](/home/krivi/internship/lean/Solutions/HKOT23TPEContraction.lean:35) (source module Solutions.HKOT23TPEContraction). HKOT23 Eq. (111), Born-test contraction of the BHH16 Definition 1 moment-operator error; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.tpe_born_contraction {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (T H : EuclideanSpace ℂ (MomentIndex d k) →L[ℂ]
      EuclideanSpace ℂ (MomentIndex d k)) (lam : ℝ) (hlam : ‖T-H‖ ≤ lam) :
    ‖inner ℂ (tpeBornTest u rows cols) ((T-H) (tpeColumnInput d k))‖ ≤
      Real.sqrt d*lam := by sorry
