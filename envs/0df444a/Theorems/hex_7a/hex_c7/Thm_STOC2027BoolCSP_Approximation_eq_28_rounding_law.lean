-- Prove2me | Theorems.hex_7a.hex_c7.Thm_STOC2027BoolCSP_Approximation_eq_28_rounding_law
-- name    : STOC2027BoolCSP.Approximation.eq_28_rounding_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:16.577646+00:00
-- url     : https://prove2.me/theorems/7ac7b086-c4e9-5497-b8b3-60d622db2ab2
-- title:
--   Rounding scores have the law of $H^{1/2}Z$
-- statement:
--   Let $k\ge 3$, $\delta=\pi/(k+1)\in(0,1]$, and let $C$ be an instance of signed $k$-conjunctions on $n$ variables. Let $(v_a)$ be arbitrary vectors in $\mathbb R^\iota$ indexed by $e,d_1,\dots,d_n$ and the clause indices, and let $B$ be the Gram matrix of the shared vectors $e,d_1,\dots,d_n$, $B_{ab}=\langle v_a,v_b\rangle$. The rounding (28)–(29) draws $g\sim N(0,I_\iota)$ and independent $\xi_0,\dots,\xi_n\sim N(0,1)$, forms
--   $$S_a=\sqrt\delta\,\langle g,v_a\rangle+\sqrt{1-\delta}\,\xi_a\qquad(a=e,d_1,\dots,d_n),$$
--   and outputs $x_i=\operatorname{sgn}(S_{d_i})\operatorname{sgn}(S_e)$. The score vector $S$ is a centered Gaussian vector with covariance (34)
--   $$H=\delta B+(1-\delta)I_{n+1},$$
--   so it has the law of $H^{1/2}Z$ with $Z\sim N(0,I_{n+1})$. Consequently, for every clause $C$,
--   $$\Pr_{g,\xi}\bigl[C\text{ is satisfied by the rounding}\bigr]=\Pr_{Z}\bigl[C\text{ is satisfied by }x_i=\operatorname{sgn}((H^{1/2}Z)_i)\operatorname{sgn}((H^{1/2}Z)_0)\bigr],$$
--   signs taken with ties at $+1$.
--
--   This identifies the exact-arithmetic rounding of Section 6 with the score-factor form $S=AZ$, $A=H^{1/2}$, that the finite-bit implementation of Section 7 approximates.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 6, equations (28)-(29), and Section 7.2, equation (34), pp. 11, 14

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open MeasureTheory ProbabilityTheory Matrix

namespace STOC2027BoolCSP.Approximation

/-- Equations (28)–(29) and (34), printed pp. 11 and 14: the shared-reference scores
`S_a = √δ ⟨g, v_a⟩ + √(1-δ) ξ_a` (`a ∈ {e, d_1, …, d_n}`) are a centered Gaussian vector with
covariance `H = δB + (1-δ)I`, `B_{ab} = ⟨v_a, v_b⟩`, hence have the law of `H^{1/2} Z` with
`Z` standard normal. Consequently each clause probability of the rounding equals the probability
that the clause is satisfied by `x_i = sgn(S_i) sgn(S_0)` computed from `S = H^{1/2} Z`. -/
theorem eq_28_rounding_law (k : ℕ) (hk : 3 ≤ k) (C : ConjInstance k) {ι : Type} [Fintype ι]
    (v : Idx C.n C.M → ι → ℝ) (c : Fin C.M) :
    C.clauseProb v c =
      (Measure.pi fun _ : Fin (C.n + 1) => gaussianReal 0 1).real
        {z | ∀ j, scoreAssignR C.n
            (psdSqrt (scoreCov k (sharedBlock (Matrix.of fun a b => v a ⬝ᵥ v b))) *ᵥ z)
            ((C.clause c).vars j) = (C.clause c).sign j} := by
  sorry

end STOC2027BoolCSP.Approximation
