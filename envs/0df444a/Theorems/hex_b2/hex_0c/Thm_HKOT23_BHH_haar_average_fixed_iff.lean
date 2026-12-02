-- Prove2me | Theorems.hex_b2.hex_0c.Thm_HKOT23_BHH_haar_average_fixed_iff
-- name    : HKOT23.BHH.haar_average_fixed_iff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:17:56.495157+00:00
-- url     : https://prove2.me/theorems/b20c1602-a49b-5803-87bd-1cbf1e2abb01
-- title:
--   Fixed vectors of a left-invariant group average
-- statement:
--   Let $G$ be a measurable group with measurable multiplication, let $\mu$ be a left-invariant probability measure on $G$, and let $E$ be a complex Banach space. Let $T:G\to\mathcal L(E)$ be an integrable monoid representation. For every $x\in E$,
--   $$\left(\int_G T(g)\,d\mu(g)\right)x=x\quad\Longleftrightarrow\quad T(g)x=x\ \text{for every }g\in G.$$
--
--   This characterizes the range of Haar averaging through simultaneous invariance.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHHaarFixedSpace.lean`, lines 9–28 (module `Solutions.HKOT23BHHHaarFixedSpace`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.haar_average_fixed_iff {G E : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (T : G →* (E →L[ℂ] E)) (hT : Integrable T μ) (x : E) :
    (∫ g,T g ∂μ) x=x ↔ ∀ g,T g x=x := by sorry
