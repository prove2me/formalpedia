-- Prove2me | Theorems.hex_98.hex_03.Thm_HKOT23_BHH_finite_local_moment_approximation
-- name    : HKOT23.BHH.finite_local_moment_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:25:21.639722+00:00
-- url     : https://prove2.me/theorems/980399a7-ae8e-4b3a-92ba-bc3e26ba4fd5
-- title:
--   Finite support simultaneously approximates local moment orders
-- statement:
--   For every probability measure μ on U(d), natural t, and ε>0, there is a probability-weighted ensemble of N actual unitaries, with 1≤N≤2(t+1)^(2d²)+1, approximating each paired moment operator of orders k+1 for 0≤k<t in operator norm by less than ε. For fixed local dimension d=4, the number of distinct gates is polynomial in t and independent of ε. This existence statement does not construct a quantum circuit selector or establish a spectral gap.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_47.hex_38.Def_HKOT23Verified_HKOT23LocalMomentFeatureModel
import Definitions.hex_06.hex_ec.Def_HKOT23Verified_HKOT23LocalMomentFeatures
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
import Theorems.hex_8e.hex_bb.Thm_HKOT23_BHH_finite_linear_feature_expectation_approximation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_local_moment_approximation (d t : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2*(t+1)^(2*d^2)+1 ∧
      ∃ gates : Fin N → Matrix.unitaryGroup (Fin d) ℂ, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
        ∀ k : Fin t, ‖(∑ i, w i • HKOT23.unitaryMomentMap d k (gates i))-
          HKOT23.averagedMoment d k μ‖ < eps := by sorry
