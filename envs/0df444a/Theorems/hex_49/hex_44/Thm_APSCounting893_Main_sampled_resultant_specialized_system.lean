-- Prove2me | Theorems.hex_49.hex_44.Thm_APSCounting893_Main_sampled_resultant_specialized_system
-- name    : APSCounting893.Main.sampled_resultant_specialized_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:54:29.795456+00:00
-- url     : https://prove2.me/theorems/494404a4-b80c-4253-8cc5-91c8ad895244
-- title:
--   Actual specialized resultant system with certified degrees and evaluation identity
-- statement:
--   For every reduced rational circuit $I$, integer sample tuple $\theta$ and rational specialization $v$ of $(\epsilon,w,t,T)$, take the actual perturbed homogeneous graph and line equations and the actual additional quadratic form. Let $U_i(v)$ denote their coefficientwise specializations and $d_i$ their prescribed degrees. Then
--   $$U_i(v)\text{ is homogeneous of degree }d_i,\qquad 0<d_i\le2^{g+1},$$
--   where $g$ is the circuit gate count. Their actual normalized homogeneous resultant is precisely the value of the rational sampled resultant:
--   $$R_{I,\theta}(v)=\operatorname{Res}_{d_0,\ldots,d_N}(U_0(v),\ldots,U_N(v)).$$
--
--   The graph and line degrees are the mission's prescribed homogenizing degrees and the final degree is two. These facts validate the actual specialized systems as inputs to the original-coefficient resultant evaluator, without a separate homogeneity, degree-bound or resultant-identification promise.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1) and (4.4), printed pp. 16, 20; Equations (5.2)–(5.3), printed p. 21; Section 6.1, printed p. 24, prescribed formal degrees and specialization for coefficient access. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The evaluation identity uses the integer-coefficient normalized universal resultant.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampled_resultant_specialized_system (I : ReducedCircuit) (theta : SampleTuple I)
    (v : Fin 4 → ℚ) :
    let s:=rationalSampleCoordinates I theta
    let forms : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) (MvPolynomial (Fin 4) ℚ):=
      Fin.lastCases (auxiliaryHForm s.2.2)
        (auxiliaryPerturbedEquation
          (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
          s.1 s.2.1 I.homogenizingDegrees)
    let degrees : Fin (I.n+(I.n+1)+1) → ℕ:=Fin.lastCases 2 I.homogenizingDegrees
    (∀ i,(MvPolynomial.map (MvPolynomial.eval v) (forms i)).IsHomogeneous (degrees i) ∧
      0 < degrees i ∧ degrees i ≤ 2^(I.C.gates.length+1)) ∧
    MvPolynomial.eval v (rationalSampledResultant I theta)=
      homogeneousResultant degrees (fun i=>MvPolynomial.map (MvPolynomial.eval v) (forms i)) := by sorry
