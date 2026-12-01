-- Prove2me | Theorems.hex_53.hex_11.Thm_APSCounting893_Main_field_nested_trailing_grid_success_probability
-- name    : APSCounting893.Main.field_nested_trailing_grid_success_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:13:49.879162+00:00
-- url     : https://prove2.me/theorems/5311a06d-c757-5c90-9d4c-ce0e422a17c9
-- title:
--   The finite-grid trailing-test success bound in arbitrary characteristic
-- statement:
--   Let $K$ be any infinite field and let $R(\Theta,t_1,\ldots,t_k,T)$ be a nonzero polynomial of total degree at most $D$. Write
--   $$
--   Q=\operatorname{TC}_{t_k}\cdots\operatorname{TC}_{t_1}R,
--   \qquad p(\Theta)=Q(\Theta,0,\ldots,0).
--   $$
--   For independent uniform parameter coefficients from a finite nonempty $B\subset K$, the sampled test satisfies
--   $$
--   \Pr_\theta\!\left[
--   \left(\operatorname{TC}_{t_k}\cdots\operatorname{TC}_{t_1}R(\theta,t,T)\right)(0)=0
--   \ \Longleftrightarrow\ p=0
--   \right]\ge1-\frac{(k+1)D}{|B|}.
--   $$
--   The right-hand condition is zero of the whole symbolic parameter polynomial. For the three extractions used by APS this gives failure at most $4D/|B|$, hence at most $1/12$ on a grid of size at least $48D$. The result applies in positive characteristic over an algebraically closed field, with sampling restricted to a finite subset.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.2 and the Schwartz–Zippel argument yielding equation (6.4), printed pp. 24–25, and Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_nested_trailing_grid_success_probability (K : Type) [Field K] [Infinite K] (s k D : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R ≠ 0) (hDegree : R.totalDegree ≤ D)
    (B : Finset K) (hB : B.Nonempty) :
    let Q := nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R
    let p := MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0)) Q
    (Set.ncard {theta : Fin s → {q // q ∈ B} |
      (MvPolynomial.eval (fun _ : Fin (k+1) => (0 : K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id K))
            (Fin.addCases (fun i => MvPolynomial.C ((theta i).val)) MvPolynomial.X) R)) = 0 ↔ p=0)} : ℝ) /
      (Fintype.card (Fin s → {q // q ∈ B}) : ℝ) ≥
        1 - (((k+1)*D : ℕ) : ℝ) / B.card := by sorry
