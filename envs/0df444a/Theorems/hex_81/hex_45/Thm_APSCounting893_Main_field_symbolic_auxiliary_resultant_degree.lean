-- Prove2me | Theorems.hex_81.hex_45.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_degree
-- name    : APSCounting893.Main.field_symbolic_auxiliary_resultant_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:24:20.521385+00:00
-- url     : https://prove2.me/theorems/81454204-77d8-50e4-a77f-d6853b9f644d
-- title:
--   The recorded D* bound for the actual symbolic auxiliary resultant in every characteristic
-- statement:
--   Let $K$ be a nontrivial commutative coefficient ring, and form the actual symbolic auxiliary resultant for a polynomial tuple $F:K^n\to K^{n+1}$. Put $N=2n+1$. If the positive homogenizing degrees $d_i$ are all at most $d$ with $d\ge2$, then its total degree in all normalization, direction, output-form and auxiliary variables satisfies
--   $$
--   \deg R_{\mathrm{symbolic}}\le
--   D_*=(N+1)(2N+1)d^N.
--   $$
--   This is precisely the recorded source bound (6.3). It applies in every characteristic and treats the actual normalized resultant and all independent sampled-parameter indeterminates. The estimate concerns parameter degree and does not require expanding the coordinate polynomials.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, equation (6.3) and its coefficient-group degree proof, printed p. 24; actual resultant (5.3), printed p. 21; Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_symbolic_auxiliary_resultant_degree
    (K : Type) [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (d : Fin (n+(n+1)) → ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hPos : ∀ i, 0 < d i) (hBound : ∀ i, d i ≤ D) :
    (fieldSymbolicAuxiliaryResultant F d).totalDegree ≤
      ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) := by sorry
