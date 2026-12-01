-- Prove2me | Theorems.hex_bd.hex_a1.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_specialization
-- name    : APSCounting893.Main.field_symbolic_auxiliary_resultant_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:20:37.862551+00:00
-- url     : https://prove2.me/theorems/bda12729-266a-5993-96a4-298890395a86
-- title:
--   Actual symbolic auxiliary-resultant specialization over arbitrary coefficient rings
-- statement:
--   Let $R$ and $K$ be commutative rings, let $\phi:R\to K$ be a coefficient homomorphism, and let $F$ be an actual polynomial tuple over $R$. Form the actual symbolic auxiliary resultant with independent normalization, line and output-form parameters. For every tuple $\theta=(c,\alpha,\lambda)$ of elements of $K$,
--   $$
--   \phi\!\left(R_{\mathrm{symbolic}}\right)(\theta,\epsilon,w,t,T)
--   =R_{\phi(F),c,\alpha,\lambda}(\epsilon,w,t,T).
--   $$
--   Both sides use the specified normalized homogeneous resultant, the same homogenizing degrees and the same quadratic infinity filter. This is exact substitution in the symbolic construction of Section 6.2, valid without a field or characteristic restriction.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, symbolic parameter resultant construction in Section 6.2, printed p. 24, actual resultant (5.3), printed p. 21, and Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_symbolic_auxiliary_resultant_specialization
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (d : Fin (n+(n+1)) → ℕ) (theta : Fin (n+n+(n+1)) → K) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp phi)
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) (fieldSymbolicAuxiliaryResultant F d) =
      auxiliaryResultant (fun j => MvPolynomial.map phi (F j))
        (fun i => theta ((i.castAdd n).castAdd (n+1)))
        (fun i => theta ((i.natAdd n).castAdd (n+1)))
        (fun i => theta (i.natAdd (n+n))) d := by sorry
