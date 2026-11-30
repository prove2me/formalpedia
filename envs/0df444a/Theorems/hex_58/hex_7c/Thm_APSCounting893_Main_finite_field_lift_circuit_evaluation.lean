-- Prove2me | Theorems.hex_58.hex_7c.Thm_APSCounting893_Main_finite_field_lift_circuit_evaluation
-- name    : APSCounting893.Main.finite_field_lift_circuit_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:59:05.569685+00:00
-- url     : https://prove2.me/theorems/587c7975-c7df-5b17-980a-08ce3475b8a2
-- title:
--   Shared power-basis circuit lifting over finite fields
-- statement:
--   Let p be a prime, and let f and g be irreducible polynomials over $\mathbb F_p$. Present fields E and H by adjoining a root of f and g respectively. Let K be any field with homomorphisms $\phi:E\to K$ and $\gamma:H\to K$. Let C be a valid division-free circuit over E, and let B be its shared coefficient-lift circuit with one extra input parameter. The construction replaces every power-basis constant by its polynomial in that parameter and retains the circuit DAG.
--
--   The circuit B is valid and division-free over H and has the same number of outputs as C. If alpha is the distinguished generator of E, then every input y with its added coordinate equal to phi(alpha) satisfies
--   $$
--   B^\gamma(y_1,\ldots,y_n,\phi(\alpha))
--   =C^\phi(y_1,\ldots,y_n).
--   $$
--   The equality holds output by output, with explicit output-label correspondence.
--
--   Both circuits are interpreted by their actual fraction-field polynomial semantics. There is no characteristic bound or assumption on the expanded output degrees. In particular, H may be the prime-field presentation $\mathbb F_p[T]/(T)$. This gives the semantic coefficient-lifting step for reducing extension-field inputs to a prime-field root-parameter system.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, arithmetic over described finite coefficient fields and succinct circuit inputs. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, finite-extension case, printed p. 50 (PDF page 52), coefficient lifting from F_p[z]/(g) to polynomials in z. https://arxiv.org/pdf/2602.17904. This is the derived shared-circuit implementation and evaluation identity for that coefficient lift, with the input scalar validity promises explicitly retained.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_lift_circuit_evaluation
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K]
    (φ : (CoefficientPresentation.finite p hp f hf).Field →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    ValidCircuit (.finite p hp g hg) (coefficientLiftCircuit C) ∧
      (∀ gate∈(coefficientLiftCircuit C).gates,match gate with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (coefficientLiftCircuit C).outputs.length=C.outputs.length,
        ∀ (y : Fin (n+1) → K),
          y (Fin.last n)=φ (CoefficientPresentation.finite p hp f hf).generator →
          ∀ j : Fin C.outputs.length,
            MvPolynomial.eval₂ γ y
              (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) (Fin.cast hCount.symm j))=
            MvPolynomial.eval₂ φ (fun i => y i.castSucc)
              (circuitPolynomials (.finite p hp f hf) C j) := by sorry
