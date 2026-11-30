-- Prove2me | Theorems.hex_53.hex_00.Thm_HKOT23_probability_ensembles_tpe_born_bound
-- name    : HKOT23.probability_ensembles_tpe_born_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-27T18:23:47.537442+00:00
-- url     : https://prove2.me/theorems/530022d5-2091-58e6-a597-80d2d7cd53dc
-- title:
--   Tensor-product-expander control of Born-weighted moments
-- statement:
--   Let mu and nu be probability distributions on the complex d-dimensional unitary group, and let u be a unit vector. Fix k entries of a measured column projector. If the operator-norm difference between the paired (k+1)-copy ensemble moment operators is at most lambda, then the corresponding Born-weighted column-monomial expectations differ in magnitude by at most sqrt(d) times lambda. The moments include the conditional measurement probabilities. This is the replacement estimate after HKOT23 Eq. (111); efficient construction of an ensemble satisfying the hypothesis is a separate theorem.
-- source:
--   Haah--Kothari--O'Donnell--Tang, arXiv:2302.14066v2, Appendix C, pp. 39-40, Eqs. (103), (110)-(111); BHH16 Definition 1 and Eqs. (4)-(6). https://arxiv.org/pdf/2302.14066v2

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
set_option autoImplicit false

namespace HKOT23
theorem probability_ensembles_tpe_born_bound {d k : ℕ}
    (μ ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (lam : ℝ) (hlam : ‖averagedMoment d k μ-averagedMoment d k ν‖ ≤ lam) :
    ‖averagedBornMoment μ u rows cols-averagedBornMoment ν u rows cols‖ ≤
      Real.sqrt d*lam := by sorry
end HKOT23
