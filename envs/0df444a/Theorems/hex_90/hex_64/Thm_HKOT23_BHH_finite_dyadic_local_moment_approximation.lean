-- Prove2me | Theorems.hex_90.hex_64.Thm_HKOT23_BHH_finite_dyadic_local_moment_approximation
-- name    : HKOT23.BHH.finite_dyadic_local_moment_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:27:43.311169+00:00
-- url     : https://prove2.me/theorems/9064d299-1d44-5b79-abc5-4d0f21d6a0a2
-- title:
--   Uniform-bit approximation of simultaneous local moments
-- statement:
--   For d>0, every probability measure μ on U(d), t≥0 and ε>0 admit N distinct local unitaries with 1≤N≤2(t+1)^(2d²)+1 and a sampler from s uniform bits, where s is the natural ceiling of log(4N/ε)/log 2. The uniform sampled average approximates every paired moment of order k+1 with k<t by less than ε in operator norm. The support is polynomial in t at d=4. No gate-selection circuit size or expander gap is concluded.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_57.Thm_HKOT23_BHH_dyadic_seed_gap_budget
import Theorems.hex_98.hex_03.Thm_HKOT23_BHH_finite_local_moment_approximation
import Theorems.hex_a0.hex_82.Thm_HKOT23_BHH_finite_uniform_average_approximation
import Theorems.hex_5d.hex_58.Thm_HKOT23_tpeMomentMatrix_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_dyadic_local_moment_approximation {d : ℕ} (hd : 0 < d) (t : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2*(t+1)^(2*d^2)+1 ∧
      ∃ gates : Fin N → Matrix.unitaryGroup (Fin d) ℂ,
        let s := ⌈Real.log (4*(N:ℝ)/eps)/Real.log 2⌉₊
        ∃ sample : QAlgorithms.Qubits s → Fin N,
          ∀ k : Fin t, ‖(1/((2^s:ℕ):ℝ)) •
              (∑ r : QAlgorithms.Qubits s, HKOT23.unitaryMomentMap d k (gates (sample r)))-
            HKOT23.averagedMoment d k μ‖ < eps := by sorry
