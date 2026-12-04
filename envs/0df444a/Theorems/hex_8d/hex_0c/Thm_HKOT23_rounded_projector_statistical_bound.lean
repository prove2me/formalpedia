-- Prove2me | Theorems.hex_8d.hex_0c.Thm_HKOT23_rounded_projector_statistical_bound
-- name    : HKOT23.rounded_projector_statistical_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:53:06.958235+00:00
-- url     : https://prove2.me/theorems/8d0cd2a3-e305-537f-a9f5-16ad5007b2fe
-- title:
--   HKOT matrix concentration is stable under uniformly rounded outcome projectors
-- statement:
--   If every single-shot column projector is computed to operator-norm error at most r/(d+1), the rounded linear estimator differs from the exact estimator by at most r on every transcript. The source moment assumptions and sample bound therefore imply the same failure allowance for the rounded estimator at radius 2r. The estimate is uniform over the pure input and requires no independence of the rounding errors.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2 Appendix C, Eq. (103) and its concentration bound. Deterministic perturbation for finite-precision computation.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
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
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.rounded_projector_statistical_bound {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hSamples : 16*145920*(204*(d:ℝ))/r^2 ≤ (m:ℝ)) (hm : 0 < m)
    (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hR : ∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r/((d:ℝ)+1)) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
    (∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
    (HKOT23.measuredBatchLaw m μ u).real
      {x | 2*r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        ((((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1)‖} ≤ 1/(d:ℝ)^100 := by sorry
