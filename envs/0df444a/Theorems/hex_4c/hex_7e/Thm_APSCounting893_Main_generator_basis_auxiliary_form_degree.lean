-- Prove2me | Theorems.hex_4c.hex_7e.Thm_APSCounting893_Main_generator_basis_auxiliary_form_degree
-- name    : APSCounting893.Main.generator_basis_auxiliary_form_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:10:53.393801+00:00
-- url     : https://prove2.me/theorems/4c7e172b-c8cc-5860-91d0-68818163a429
-- title:
--   Power-basis parameter degree of actual homogeneous auxiliary-form coefficients
-- statement:
--   Let $R$ be a nontrivial commutative coefficient ring and let $F:R^n\to R^{n+1}$ be a polynomial tuple. Represent every sampled normalization, line-direction and separating-form parameter by an integer-coordinate polynomial of degree less than $b$ in a generator $z$. Form the actual perturbed homogeneous auxiliary equations and quadratic infinity filter, retaining the four auxiliary variables $\epsilon,w,t,T$.
--
--   For every homogeneous coefficient $p$ of any of these forms, regarded as a polynomial over $R$ in $z,\epsilon,w,t,T$, one has
--   $$
--   \deg p\le b+(2n+1)+1.
--   $$
--   The estimate is valid for all integer parameter coordinates, all homogenizing degrees, and every characteristic. It supplies a fixed-variable interpolation bound for the actual finite-field power-basis coefficient representation.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, coefficient-group degree argument for equation (6.3), printed p. 24, combined with the power-basis representation in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.generator_basis_auxiliary_form_degree
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R) (xs : List ℤ) (b : ℕ)
    (d : Fin (n+(n+1)) → ℕ) :
    let params := (fun j => @Polynomial.ofFn R _ (fun a b => Classical.propDecidable (a=b)) b (fun r : Fin b => (((xs[j*b+r.val]?).getD 0) : R)))
    let forms : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => params (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => params j.val) (fun j => params (n+j.val)) d)
    ∀ i e,((MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5))) (fun j : Fin 4 => MvPolynomial.X j.succ)) ((forms i).coeff e)).totalDegree ≤ b+(n+(n+1))+1 := by sorry
