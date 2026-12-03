-- Prove2me | Theorems.hex_53.hex_f7.Thm_HKOT23_BHH_pureHaar_moments_of_unitary_commutant_span
-- name    : HKOT23.BHH.pureHaar_moments_of_unitary_commutant_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:22.590159+00:00
-- url     : https://prove2.me/theorems/53f70b20-bbd8-5198-a1fd-6e622f3b9cd7
-- title:
--   Pure Haar moments from the unitary commutant span property
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $r\in\mathbb N$. Assume the Schur–Weyl span property at $(d,r)$: every matrix commuting with all $U^{\otimes r}$, $U\in\mathrm U(d)$, lies in the span of the tensor permutations $P_\pi$. For a Haar-distributed pure vector $v$, every entry of $(vv^*)^{\otimes r}$ is integrable, and
--   $$\mathbb E_{v\sim\mathrm{pureHaar}(H)}(vv^*)^{\otimes r}=\frac{\sum_{\pi\in S_r}P_\pi}{\prod_{j=0}^{r-1}(d+j)}.$$
--
--   This derives the explicit pure-state Haar moment identity from the stated commutant hypothesis.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarMomentInvariance.lean`, lines 83–95 (module `Solutions.HKOT23HaarMomentInvariance`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_31.hex_3c.Thm_HKOT23_BHH_permutation_span_trace_one
import Theorems.hex_33.hex_a9.Thm_HKOT23_BHH_pureHaar_tensor_permutation_fixed
import Theorems.hex_bb.hex_57.Thm_HKOT23_BHH_pureHaar_tensor_trace_one
import Theorems.hex_f7.hex_22.Thm_HKOT23_BHH_pureHaar_tensor_unitary_commutes
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.BHH.pureHaar_moments_of_unitary_commutant_span {d : ℕ} (hd : 0 < d)
    (H : HaarBasis d) (r : ℕ)
    (hSW : ∀ M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ,
      (∀ U : IncoherentPurity.Adaptive.Unitary d,tensorPower U.val r*M=M*tensorPower U.val r) →
        M ∈ Submodule.span ℂ (Set.range (permutationOp d r))) :
    (∀ i j,Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
      HKOT23.BHH.pureHaarTensorMatrix H r=
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by sorry
