-- Prove2me | Theorems.hex_9b.hex_62.Thm_APSCounting893_Main_number_field_lift_circuit_evaluation
-- name    : APSCounting893.Main.number_field_lift_circuit_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:39:46.511269+00:00
-- url     : https://prove2.me/theorems/9b62d470-4ad4-5155-9e55-3456bd13f152
-- title:
--   Evaluation of the number-field coefficient lift at every defining root
-- statement:
--   Let f be an irreducible rational defining polynomial, let beta be any complex root of f, and let C be a valid division-free arithmetic circuit over the presented number field K obtained by adjoining a root of f. Let Clift be the rational circuit obtained by replacing each power-basis coefficient list by its polynomial in one additional input z.
--
--   The lifted circuit is valid and division-free over the rationals and has the same number of outputs as C. There is an injective ring homomorphism phi from K into the complex numbers such that, for every complex input tuple y with final coordinate beta,
--   $$
--   \widetilde F(y_1,\ldots,y_n,\beta)
--   =\phi\bigl(F(y_1,\ldots,y_n)\bigr).
--   $$
--   Here the right-hand side means polynomial evaluation using phi on coefficients. Equality is asserted at every corresponding output, with the output-count identification explicit.
--
--   This establishes correctness of the actual circuit construction on each root hyperplane. It does not yet equate APS of the unspecialized lifted map with APS of the original map.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field representations and coefficient-field extension, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Compare AGS26 Lemma 6.8, printed p. 50, coefficient lifting to an algebraic parameter. This contribution implements the coefficient-lifting step with a shared arithmetic circuit; the weighted APS specialization step is separate.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.number_field_lift_circuit_evaluation
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit .rational (coefficientLiftCircuit C) ∧
      (∀ g∈(coefficientLiftCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
        Function.Injective φ ∧
        ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
          ∀ (y : Fin (n+1) → ℂ),y (Fin.last n)=β →
            ∀ j : Fin C.outputs.length,
              MvPolynomial.eval₂ (algebraMap ℚ ℂ) y
                (circuitPolynomials .rational (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
              MvPolynomial.eval₂ φ (fun i => y i.castSucc)
                (circuitPolynomials (.number f hf) C j) := by sorry
