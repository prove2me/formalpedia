-- Prove2me | Theorems.hex_78.hex_30.Thm_APSCounting893_Main_symbolic_sampled_resultant_properties
-- name    : APSCounting893.Main.symbolic_sampled_resultant_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:02:56.13096+00:00
-- url     : https://prove2.me/theorems/7830d359-c392-59ae-806a-ab0fe1172078
-- title:
--   The symbolic resultant is nonzero and specializes to the actual resultant
-- statement:
--   For every reduced rational circuit $I$, its symbolic normalized homogeneous resultant satisfies
--   $$
--   R_\Theta\ne0.
--   $$
--   For every field $K$ equipped with a rational-field embedding and every tuple $\theta=(c,\alpha,\lambda)$ in $K$, specialization of the parameter variables is exactly the auxiliary resultant constructed from the circuit polynomials over $K$:
--   $$
--   R_\Theta(\theta,\epsilon,w,t,T)
--   =\operatorname{Res}(\widetilde G_1^\theta,\ldots,\widetilde G_N^\theta,H^\theta_{T,w}).
--   $$
--   The homogenizing degrees are unchanged. The identity holds for every parameter tuple, including unsuccessful geometric choices, and in particular for every integer sample used by the algorithm. These are the actual normalized resultants, defined independently of the factorization criterion.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2 and Remark 6.3, printed pp. 24–25, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.symbolic_sampled_resultant_properties (I : ReducedCircuit) :
    symbolicSampledResultant I ≠ 0 ∧
    ∀ (K : Type) [Field K] [Algebra ℚ K]
      (theta : Fin (I.n+I.n+(I.n+1)) → K),
      specializeParameters (k:=3) theta (symbolicSampledResultant I) =
        auxiliaryResultant
          (fun j => MvPolynomial.map (algebraMap ℚ K)
            (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
          (fun i => theta ((i.castAdd I.n).castAdd (I.n+1)))
          (fun i => theta ((i.natAdd I.n).castAdd (I.n+1)))
          (fun i => theta (i.natAdd (I.n+I.n))) I.homogenizingDegrees := by sorry
