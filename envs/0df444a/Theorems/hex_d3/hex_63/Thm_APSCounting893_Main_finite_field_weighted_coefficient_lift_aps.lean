-- Prove2me | Theorems.hex_d3.hex_63.Thm_APSCounting893_Main_finite_field_weighted_coefficient_lift_aps
-- name    : APSCounting893.Main.finite_field_weighted_coefficient_lift_aps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:02:02.661719+00:00
-- url     : https://prove2.me/theorems/d363aab2-d4a0-5cf9-a111-ec0fd2925eb6
-- title:
--   Finite-field APS through a weighted power-basis coefficient lift
-- statement:
--   Let p be any prime, let f and g be irreducible over $\mathbb F_p$, and present fields E and H by adjoining their respective roots. Let K be algebraically closed with homomorphisms $\sigma:\mathbb F_p\to K$ and $\gamma:H\to K$. Let C be a valid division-free circuit over E, and let B be its shared coefficient-lift circuit with final input parameter Z. Interpret B over H and then map its output coefficients to K by gamma, obtaining a polynomial map F on n plus one inputs.
--
--   Let D bound every output degree of F, and put $d=\deg f$. Then
--   $$
--   \operatorname{APS}_E(C)
--   \iff
--   0\in\overline{\left\{
--   \left(F(y),f^\sigma(y_Z),(f^\sigma(y_Z)y_i^{dD})_{i=1}^{n+1}\right):
--   y\in K^{n+1}
--   \right\}}.
--   $$
--   The left side uses the actual algebraic closure of the presented source field, and the right side is the actual Zariski image closure over K. No characteristic bound, separability assumption, or bound on approximate input poles is imposed.
--
--   In particular H may be the prime-field presentation $\mathbb F_p[T]/(T)$. This is the geometric correctness assertion needed to eliminate finite-extension coefficients with a weighted root parameter. D is an explicit intermediate degree bound; this theorem does not impose a polynomial-degree promise on the original circuit or assert a running-time bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, finite coefficient fields, actual Laurent algebraic closure and residue specialization; Theorem 3.11, printed p. 13; Proposition 4.5, printed p. 18. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed p. 50 (PDF page 52), representing finite extensions by a root parameter. https://arxiv.org/pdf/2602.17904. This is a derived coefficient-lifting APS implementation lemma combining the proved shared-circuit semantics with arbitrary-characteristic weighted parameter specialization; the pole-control outputs are explicitly retained.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_weighted_coefficient_lift_aps
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K] [IsAlgClosed K] (σ : ZMod p →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)).totalDegree≤D) :
    (0 : Affine K ((coefficientLiftCircuit C).outputs.length+(1+(n+1))))∈imageClosure
      (weightedParameterSystem
        (fun k => MvPolynomial.map γ
          (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k))
        (f.map σ) (Fin.last n) D) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by sorry
