-- Prove2me | Theorems.hex_4d.hex_6d.Thm_APSCounting893_Main_parametric_circuit_coefficient_nodes
-- name    : APSCounting893.Main.parametric_circuit_coefficient_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:17:04.529647+00:00
-- url     : https://prove2.me/theorems/4d6d8c1a-f0fa-5e26-8c75-7a4dc60e3093
-- title:
--   Uniform coefficient access for actual parametric resultant input forms with implicit monomial parameters
-- statement:
--   A single Counting Hierarchy oracle at a fixed level accesses the coefficients of the actual auxiliary homogeneous forms when both the original input polynomials and the normalization parameters depend on one formal variable.
--
--   Let $C$ be a valid division-free rational circuit with inputs $(u,x_1,\ldots,x_r)$ and $r+1$ outputs. Regard each output as a polynomial in the $x_i$ with coefficients in $\mathbb Q[u]$, and put $D=2^{\#\mathrm{gates}(C)+1}$. For an arbitrary binary integer $B\ge1$, use normalization parameter $j$ equal to
--   $$
--   u^{B^{j+1}}\qquad(0\le j\le3r).
--   $$
--   Form the actual graph equations, line equations, common-degree homogenizations, monomial perturbations and separating quadratic. Each homogeneous-form coefficient is a polynomial in
--   $$
--   (u,\epsilon,w,t,T).
--   $$
--   Prepend an unused sixth variable. For every polynomial-time computable Kronecker box base, a polynomial-time query map accesses every coefficient of every form, specified by binary homogeneous and six-variable monomial indices. The oracle has uniformly exponential output-bit bounds and positive rational-node denominators.
--
--   No monomial parameter is expanded into its exponentially long coefficient array. No image-dimension hypothesis is needed for this input-form coefficient computation.
-- source:
--   Derived polynomial-parameter version of the actual auxiliary forms in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Eqs. (4.4), (5.2), (5.3), (5.4), printed pp. 18–22, and uniform coefficient access in Theorem 6.4, printed pp. 25–26. Deterministic parameter substitution follows Lemma 6.2, printed pp. 24–25. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Equiv
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.parametric_circuit_coefficient_nodes (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × (ℕ × ℕ)) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length≤2^polyBound c d z.length) ∧ RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat (encPair encNat encNat))) encBits ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (B : ℕ) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 1≤B →
        ∀ (k : Fin (r+(r+1)+1)) (t v : ℕ),
          let x := (frame (C.encode++encodeList encodeInt [])++B.bits)
          let D := 2^(C.gates.length+1)
          let F := fun j : Fin (r+1) => ((MvPolynomial.renameEquiv ℚ (_root_.finSuccEquiv r)).trans (MvPolynomial.optionEquivRight ℚ (Fin r)))
            (circuitPolynomials .rational C (Fin.cast hOutput.symm j))
          let params : ℕ → Polynomial ℚ := fun j => Polynomial.X^(B^(j+1))
          let forms : Fin (r+(r+1)+1) →
              MvPolynomial (Fin (r+(r+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (r+1) => params (r+r+j.val)))
              (auxiliaryPerturbedEquation F (fun j => params j.val) (fun j => params (r+j.val)) (fun _ => D))
          rationalNodeValue G (source (x,(k.val,(t,v))))=
            (MvPolynomial.rename Fin.succ ((MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5))) (fun j : Fin 4 => MvPolynomial.X j.succ)) ((forms k).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin (r+(r+1)+1) => t/(D+2)^i.val%(D+2)))))).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin 6 => v/(boxBase x)^i.val%boxBase x)) := by sorry
