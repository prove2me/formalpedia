-- Prove2me | Theorems.hex_c6.hex_30.Thm_APSCounting893_Main_bounded_affine_projection_characterization
-- name    : APSCounting893.Main.bounded_affine_projection_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:19:11.044284+00:00
-- url     : https://prove2.me/theorems/c6308aa5-1d70-5e11-aee6-dfe076e48d69
-- title:
--   APS by bounded affine restrictions and universal output projections
-- statement:
--   Let $F:\mathbb C^n\to\mathbb C^{m+1}$ have image-closure dimension $0<r<m+1$, and let $d=\max(1,\deg f_i)$. For integer coefficients $s=(B,b)$ define the restricted map $G_s(u)=F(Bu+b)$. Then
--   $$
--   \operatorname{APS}(F)
--   \iff
--   \exists s\in\{0,\ldots,rd\}^{\,n(r+1)}
--   \left[
--   \dim\overline{\operatorname{im}G_s}=r
--   \;\land\;
--   \forall A\in\{0,\ldots,(r+1)d^r\}^{(r+1)(m+1)},
--   \left(\dim\overline{\operatorname{im}(AG_s)}=r
--   \Longrightarrow \operatorname{APS}(AG_s)\right)
--   \right].
--   $$
--   Both choices use explicitly bounded nonnegative integers. Every final map tested under the dimension promise has $r$ inputs and $r+1$ outputs, exactly the reduced setting.
--
--   This bounded existential–universal form gives an alternative implementation of the input reduction used in the proof of Theorem 1.3. Its bounds have polynomial binary length for succinct circuit inputs. It retains the actual image closures and image dimensions; no approximate-solution oracle is part of the reduction data.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.13, Proposition 3.14 and the following polynomial-size observation, Section 3.3, printed pp. 14–15, and proof of Theorem 1.3, pp. 26–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Bounded-quantifier variant of the geometric input reduction.

import Definitions.hex_d5.hex_36.Def_APSCounting893_Main_RandomReduction
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.bounded_affine_projection_characterization {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (hr : 0 < r) (hrm : r < m+1)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    let G : (Fin n × Fin (r+1) → ℕ) → PolynomialMap ℂ r (m+1) :=
      fun s i => MvPolynomial.eval₂Hom MvPolynomial.C
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) (F i)
    hasAPS F ↔ ∃ s : Fin n × Fin (r+1) → ℕ,
      (∀ a, s a ≤ r*inputDegree F) ∧
      RSCapacity.algDim (imageClosure (G s))=((r : ℕ∞) : WithBot ℕ∞) ∧
      ∀ A : Fin (r+1) × Fin (m+1) → ℕ,
        (∀ a, A a ≤ (r+1)*(inputDegree F)^r) →
        RSCapacity.algDim (imageClosure
          (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j))=
            ((r : ℕ∞) : WithBot ℕ∞) →
        hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j) := by sorry
