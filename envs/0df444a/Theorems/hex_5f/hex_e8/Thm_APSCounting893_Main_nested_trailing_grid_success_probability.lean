-- Prove2me | Theorems.hex_5f.hex_e8.Thm_APSCounting893_Main_nested_trailing_grid_success_probability
-- name    : APSCounting893.Main.nested_trailing_grid_success_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:44:21.909671+00:00
-- url     : https://prove2.me/theorems/5fe809bb-304a-5fcb-9cf4-b34800a44a56
-- title:
--   Equation (6.4) — Finite-grid correctness of the nested trailing test
-- statement:
--   Let $R(\Theta,t_1,\ldots,t_k,T)$ be a nonzero rational polynomial of total degree at most $D$, where $\Theta$ has $s$ coordinates. Write
--   $$
--   p(\Theta)=\left(\mathrm{TC}_{t_k}\cdots\mathrm{TC}_{t_1}R\right)(\Theta,0).
--   $$
--   For any finite nonempty $B\subset\mathbb Q$, choose each coordinate of $\theta$ independently and uniformly from $B$. Then
--   $$
--   \Pr_\theta\!\left[
--   \left(\mathrm{TC}_{t_k}\cdots\mathrm{TC}_{t_1}R(\theta,t_1,\ldots,t_k,T)\right)(0)=0
--   \iff p=0
--   \right]\ge 1-\frac{(k+1)D}{|B|}.
--   $$
--   The equality $p=0$ means that the symbolic polynomial is identically zero. For the three auxiliary variables of APS this gives the source bound $4D/|B|$. This bound accounts both for instability of trailing extraction and for accidental vanishing on a no-instance.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.2 and the Schwartz–Zippel argument yielding Equation (6.4), printed pp. 24–25, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.nested_trailing_grid_success_probability (s k D : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) ℚ) (hR : R ≠ 0) (hDegree : R.totalDegree ≤ D)
    (B : Finset ℚ) (hB : B.Nonempty) :
    let Q := nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R
    let p := MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0)) Q
    (Set.ncard {theta : Fin s → {q // q ∈ B} |
      (MvPolynomial.eval (fun _ : Fin (k+1) => (0 : ℚ))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          (specializeParameters (fun j => (theta j).val) R)) = 0 ↔ p=0)} : ℝ) /
      (Fintype.card (Fin s → {q // q ∈ B}) : ℝ) ≥
        1 - (((k+1)*D : ℕ) : ℝ) / B.card := by sorry
