-- Prove2me | Theorems.hex_69.hex_15.Thm_APSCounting893_Main_prime_field_division_free_integer_lift
-- name    : APSCounting893.Main.prime_field_division_free_integer_lift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:20:38.224207+00:00
-- url     : https://prove2.me/theorems/6915f385-3399-52ca-a93d-9e36d3ca2340
-- title:
--   The same division-free prime-field circuit has an actual integer polynomial lift
-- statement:
--   Let p be a prime and let C be a valid division-free arithmetic circuit over the standard prime-field presentation $\mathbb F_p=\mathbb F_p[z]/(z)$. With the same gates, constants, wire indices, and outputs, C is a valid rational circuit. There are actual integer polynomials $F_j$ such that for every output j,
--   $$
--   C_{\mathbb Q,j}=F_j\otimes_{\mathbb Z}\mathbb Q,\qquad
--   C_{\mathbb F_p,j}=F_j\bmod p.
--   $$
--   The equality is between represented polynomials before pointwise evaluation. The hypotheses impose no expanded degree or coefficient-height bound. The prime-field scalar validity conditions already make every scalar coordinate a canonical denominator-one residue, so the circuit graph and its binary encoding are unchanged. This supplies integer lifting of succinct prime-field inputs for the resultant coefficient algorithm.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, prime-field case (lifting coefficients to integers before resultant evaluation), printed p. 49 (PDF p. 51), https://arxiv.org/pdf/2602.17904. Succinct circuit application in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and Remark 6.7, printed pp. 25, 27.

import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.prime_field_division_free_integer_lift (p : ℕ) (hp:p.Prime)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid:ValidCircuit (primeCoefficientPresentation p hp) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True) :
    ValidCircuit CoefficientPresentation.rational C ∧
      ∃ F : Fin C.outputs.length → MvPolynomial (Fin n) ℤ,
        (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
          circuitPolynomials CoefficientPresentation.rational C j) ∧
        (∀ j,MvPolynomial.map (Int.castRingHom (primeCoefficientPresentation p hp).Field) (F j)=
          circuitPolynomials (primeCoefficientPresentation p hp) C j) := by sorry
