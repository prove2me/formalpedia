-- Prove2me | Theorems.hex_c1.hex_44.Thm_HKOT23_measuredPair_column_moment
-- name    : HKOT23.measuredPair_column_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:39:55.778191+00:00
-- url     : https://prove2.me/theorems/c144e3cf-3c90-5281-b0b9-a65f84dfa866
-- title:
--   A measured-column monomial equals its averaged Born moment
-- statement:
--   Let $d,k\in\mathbb N$, let $\mu$ be a probability measure on $\mathrm U(d)$, let $u\in\mathbb C^d$, and let $a,b:\{0,\ldots,k-1\}\to\{0,\ldots,d-1\}$ be row and column lists. Put $C(V,j;a,b)=\prod_q V_{a_qj}\overline{V_{b_qj}}$. Then
--   $$\int C(V,j;a,b)\,d\mathrm{measuredPairLaw}(\mu,u)(V,j)=\int\sum_j |(V^*u)_j|^2C(V,j;a,b)\,d\mu(V).$$
--
--   The right side is $\mathrm{averagedBornMoment}(\mu,u,a,b)$. No normalization of $u$ is required for this integral identity. This connects the measured-pair measure with the algebraic Born moments.
-- source:
--   Local Lean source: `Solutions/HKOT23MeasuredMoments.lean`, lines 44–71 (module `Solutions.HKOT23MeasuredMoments`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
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
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.measuredPair_column_moment {d k : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    (∫ z, columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols
      ∂HKOT23.measuredPairLaw μ u) = averagedBornMoment μ u rows cols := by sorry
