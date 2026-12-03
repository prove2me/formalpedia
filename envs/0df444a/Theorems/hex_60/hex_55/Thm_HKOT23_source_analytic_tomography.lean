-- Prove2me | Theorems.hex_60.hex_55.Thm_HKOT23_source_analytic_tomography
-- name    : HKOT23.source_analytic_tomography
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:33:02.681269+00:00
-- url     : https://prove2.me/theorems/605544ff-d4a6-58a6-afae-a054ec368f78
-- title:
--   Conditional analytic tomography from uniform moment-operator approximation
-- statement:
--   For every $d\ge1$, there exists a map $R:\mathbb C^{d\times d}\to\mathbb C^d$ with the following uniform guarantee. Let $H$ be a Haar basis law, let $\mu$ be a probability law on $\mathrm U(d)$, and let $m\in\mathbb N$, $0<\tau\le1$ satisfy $m\ge16\cdot145920\cdot204\cdot72\,d/\tau$. Define
--   $$r=\sqrt{\tau/72},\qquad p=\left\lceil204(\log d+1)\right\rceil,\qquad \lambda=\frac{(d^{-100}/2)r^{2p}}{(d+1+md^2)^{2p}m\sqrt d}.$$
--
--   Here $\log$ is natural, and $M_s(\nu)$ denotes the averaged $(s+1)$-copy paired unitary moment operator for law $\nu$. Assume
--   $$\|M_s(\mu)-M_s(\mathrm{haarReferenceLaw}(H))\|_{\rm op}\le\lambda\quad\text{for every }0\le s\le2p.$$
--   For every unit input $u$, draw $m$ independent basis-and-Born-outcome pairs from $\mu$, form $L=\frac{d+1}{m}\sum_tV_te_{J_t}e_{J_t}^*V_t^*-I_d$, and put $v=R(L)$. Then
--   $$\Pr\bigl\{\neg(\|v\|=1\ \text{and}\ |\langle u,v\rangle|\ge1-\tau)\bigr\}\le d^{-100}.$$
--
--   This is the analytic tomography consequence under the explicit source moment-approximation hypothesis.
-- source:
--   Local Lean source: `Solutions/HKOT23SourceAnalyticTomography.lean`, lines 34–83 (module `Solutions.HKOT23SourceAnalyticTomography`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_8e.hex_25.Thm_HKOT23_source_reconstruction_map
import Theorems.hex_be.hex_62.Thm_HKOT23_source_statistical_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.source_analytic_tomography {d : ℕ} (hd : 0 < d) :
    ∃ reconstruct : Matrix (Fin d) (Fin d) ℂ → EuclideanSpace ℂ (Fin d),
      ∀ (H : IncoherentPurity.Adaptive.HaarBasis d)
        (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
        (m : ℕ) (tau : ℝ), 0 < tau → tau ≤ 1 →
        16*145920*204*72*(d:ℝ)/tau ≤ (m:ℝ) →
        let r := Real.sqrt (tau/72)
        let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
        let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
          (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
        (∀ s : ℕ, s ≤ 2*p →
          ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 →
          (HKOT23.measuredBatchLaw m μ u).real
            {x | let v := reconstruct (linearEstimate (fun j => (x j).1.val) (fun j => (x j).2))
              ¬ (‖v‖=1 ∧ 1-tau ≤ ‖inner ℂ u v‖)} ≤ 1/(d:ℝ)^100 := by sorry
