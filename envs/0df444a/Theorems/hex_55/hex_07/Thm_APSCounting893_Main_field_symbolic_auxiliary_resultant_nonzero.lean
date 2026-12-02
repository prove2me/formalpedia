-- Prove2me | Theorems.hex_55.hex_07.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_nonzero
-- name    : APSCounting893.Main.field_symbolic_auxiliary_resultant_nonzero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T07:49:16.001433+00:00
-- url     : https://prove2.me/theorems/55074c75-cad6-586f-97b2-cd42430030c9
-- title:
--   The actual symbolic auxiliary resultant is nonzero in every characteristic
-- statement:
--   Let $K$ be any field and let $F=(f_1,\ldots,f_{n+1})$ be polynomials in $n$ variables. Choose a common homogenizing degree $D\ge1$ bounding every $\deg f_i$. The actual normalized symbolic auxiliary resultant of Section 6.2, with all graph and line equations homogenized to degree $D$, satisfies
--   $$
--   R_{\mathrm{symbolic}}\ne0.
--   $$
--   This establishes the nonvanishing hypothesis for nested trailing-coefficient stability before any geometric parameter choices. It holds in arbitrary characteristic and does not require the map to have full image dimension.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, actual resultant (5.3) and Lemma 5.2, printed p. 21, symbolic construction and fixed homogenizing degrees in Section 6.2, printed p. 24, Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_symbolic_auxiliary_resultant_nonzero
    (K : Type) [Field K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (D : ℕ) (hD : 1 ≤ D) (hF : ∀ j,(F j).totalDegree ≤ D) :
    fieldSymbolicAuxiliaryResultant F (fun _ => D) ≠ 0 := by sorry
