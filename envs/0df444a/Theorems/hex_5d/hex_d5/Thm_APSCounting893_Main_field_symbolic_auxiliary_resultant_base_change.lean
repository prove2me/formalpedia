-- Prove2me | Theorems.hex_5d.hex_d5.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_base_change
-- name    : APSCounting893.Main.field_symbolic_auxiliary_resultant_base_change
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:06:47.770248+00:00
-- url     : https://prove2.me/theorems/5dd50dbd-2d0a-538b-b032-60118aae2d90
-- title:
--   The actual symbolic auxiliary resultant commutes with coefficient-ring base change
-- statement:
--   For commutative rings $R,K$, any homomorphism $\phi:R\to K$, and any polynomial tuple $F$, the actual symbolic auxiliary resultant satisfies
--   $$
--   \phi(R_{\mathrm{symbolic},F})=R_{\mathrm{symbolic},\phi(F)}.
--   $$
--   The independent normalization, line and output-form parameters remain indeterminates on both sides, with unchanged auxiliary variables and homogenizing degrees. This permits the finite-field algorithm to pass to a larger finite extension while retaining the same symbolic resultant identity.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, actual resultant (5.3), printed p. 21, symbolic construction in Section 6.2, printed p. 24, and finite extension sampling in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_symbolic_auxiliary_resultant_base_change
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R) (d : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map phi (fieldSymbolicAuxiliaryResultant F d) =
      fieldSymbolicAuxiliaryResultant (fun j => MvPolynomial.map phi (F j)) d := by sorry
