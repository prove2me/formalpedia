-- Prove2me | Theorems.hex_a2.hex_e9.Thm_HKOT23_BHH_tensor_pencil_commutation_complexify
-- name    : HKOT23.BHH.tensor_pencil_commutation_complexify
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:25.820162+00:00
-- url     : https://prove2.me/theorems/a2e96436-e44a-5c9a-84b7-997faee798d5
-- title:
--   Tensor-pencil commutation extends from real to complex parameters
-- statement:
--   Let $d,r\in\mathbb N$, let $T$ be a complex matrix indexed by length-$r$ words over $d$ symbols, and let $H,K\in M_d(\mathbb C)$ be arbitrary matrices. Suppose
--   $$(H+tK)^{\otimes r}T=T(H+tK)^{\otimes r}\qquad(t\in\mathbb R).$$
--   Then, for every $z\in\mathbb C$,
--   $$(H+zK)^{\otimes r}T=T(H+zK)^{\otimes r}.$$
--
--   This polynomial continuation step extends real-parameter commutation identities in the Schur–Weyl proof.
-- source:
--   Local proved source: [Solutions/HKOT23UnitaryTensorMatrixExtension.lean, lines 25–55](/home/krivi/internship/lean/Solutions/HKOT23UnitaryTensorMatrixExtension.lean:25) (source module Solutions.HKOT23UnitaryTensorMatrixExtension). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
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
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.tensor_pencil_commutation_complexify {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (H K : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ t : ℝ,tensorPower (H+(t:ℂ) • K) r*T=T*tensorPower (H+(t:ℂ) • K) r)
    (z : ℂ) :
    tensorPower (H+z • K) r*T=T*tensorPower (H+z • K) r := by sorry
