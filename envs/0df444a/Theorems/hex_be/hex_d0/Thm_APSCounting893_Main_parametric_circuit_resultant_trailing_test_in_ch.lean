-- Prove2me | Theorems.hex_be.hex_d0.Thm_APSCounting893_Main_parametric_circuit_resultant_trailing_test_in_ch
-- name    : APSCounting893.Main.parametric_circuit_resultant_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:50:28.441152+00:00
-- url     : https://prove2.me/theorems/bed0ae49-8d80-579c-a312-3227bea8602d
-- title:
--   Uniform trailing test for the actual parametric circuit resultant in arbitrary characteristic
-- statement:
--   There is one total language in the Counting Hierarchy that computes the actual parametric auxiliary resultant test uniformly in all the input data.
--
--   Let $C$ be a valid division-free rational circuit with inputs $(u,x_1,\ldots,x_r)$ and $r+1$ outputs, and let $H$ be an integer polynomial lift of its represented tuple. Regard $H$ as a tuple of polynomials in the $x_i$ over $\mathbb Z[u]$. Put $D=2^{\#\mathrm{gates}(C)+1}$. Given a binary integer $B\ge1$, use normalization parameter $j$ equal to $u^{B^{j+1}}$.
--
--   For any prime $p$ and any monic polynomial $f$ of positive degree over $\mathbb F_p$, reduce the integer coefficients into $A=\mathbb F_p[z]/(f)$ and let $\mathcal R\in A[u,\epsilon,w,t,T]$ be the actual auxiliary resultant with these parameter polynomials and common homogenizing degree $D$. Then
--   $$
--   L(\operatorname{encode}(C,B,p,f))
--   \iff
--   \left.\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_{\epsilon}\mathcal R
--   \right|_{\epsilon=w=t=T=0}=0
--   \quad\text{in }A[u].
--   $$
--   The language and hierarchy level are fixed across all circuits, bases, characteristics and quotient presentations. No image-dimension, irreducibility, field-cardinality or nonzero-resultant hypothesis is needed merely to perform this computation.
-- source:
--   Derived parametric version of Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, actual auxiliary resultant Eq. (5.4) (printed pp. 21–22), uniform coefficient access Theorem 6.4 and trailing test Lemma 6.5 (printed pp. 25–26), and Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.Algebra.MvPolynomial.Equiv
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.parametric_circuit_resultant_trailing_test_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (B : ℕ) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 1≤B →
        let x := (frame (C.encode++encodeList encodeInt [])++B.bits)
        let delta := 2^(C.gates.length+1)
        ∀ H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (H j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),f.Monic → 0<f.natDegree →
            let F := fun j => ((MvPolynomial.renameEquiv ℤ (_root_.finSuccEquiv r)).trans (MvPolynomial.optionEquivRight ℤ (Fin r))) (H j)
            let params : ℕ → Polynomial ℤ := fun j => Polynomial.X^(B^(j+1))
            let R := MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom (AdjoinRoot f)))
              (auxiliaryResultant F
                (fun j : Fin r => params j.val) (fun j : Fin r => params (r+j.val))
                (fun j : Fin (r+1) => params (r+r+j.val)) (fun _ => delta))
            L (pairWord x (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial (AdjoinRoot f))) (nestedTrailing [0,1,2] R)=0 := by sorry
