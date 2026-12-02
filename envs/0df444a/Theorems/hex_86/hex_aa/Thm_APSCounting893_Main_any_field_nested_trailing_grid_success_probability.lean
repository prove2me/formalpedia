-- Prove2me | Theorems.hex_86.hex_aa.Thm_APSCounting893_Main_any_field_nested_trailing_grid_success_probability
-- name    : APSCounting893.Main.any_field_nested_trailing_grid_success_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:03:00.414324+00:00
-- url     : https://prove2.me/theorems/86aa5b2d-1252-55eb-ab1a-7e5dc74429df
-- title:
--   Nested trailing-coefficient sampling succeeds over finite as well as infinite fields
-- statement:
--   Let $K$ be any field, let $R(\Theta,t_1,\ldots,t_k,T)\ne0$ have total degree at most $D$, and let $B\subseteq K$ be finite and nonempty. Write $p(\Theta)$ for the polynomial obtained by taking the $k$ nested trailing coefficients and then setting all auxiliary variables to zero. If every parameter is sampled independently and uniformly from $B$, then
--   $$
--   \Pr\!\left[
--   (\operatorname{TC}_{t_k}\cdots\operatorname{TC}_{t_1}R(\theta))(0)=0
--   \iff p=0
--   \right]\ge1-\frac{(k+1)D}{|B|}.
--   $$
--   This includes finite fields without a characteristic restriction. For $k=3$ it gives the source's $4D/|B|$ error allocation for the resultant trailing-coefficient test.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.2 and probability estimate (6.4), printed pp. 24–25, extended to finite coefficient fields as in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.any_field_nested_trailing_grid_success_probability
    (K : Type) [Field K] (s k D : ℕ)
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
