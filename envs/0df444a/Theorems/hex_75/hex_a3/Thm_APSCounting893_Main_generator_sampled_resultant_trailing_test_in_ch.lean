-- Prove2me | Theorems.hex_75.hex_a3.Thm_APSCounting893_Main_generator_sampled_resultant_trailing_test_in_ch
-- name    : APSCounting893.Main.generator_sampled_resultant_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:43:12.124149+00:00
-- url     : https://prove2.me/theorems/75a39b6b-4ea7-5a1d-a57f-d7335bda4ba9
-- title:
--   Uniform finite-extension trailing test for the actual sampled circuit resultant
-- statement:
--   There is one total language $L$ in the Counting Hierarchy with the following property. Let $C$ be a valid division-free rational arithmetic circuit with $n$ inputs and $n+1$ outputs, and let $F$ be any integer polynomial lift of its represented tuple. Append arbitrary integer power-basis parameter coordinates of block length $b$. For any prime $p$ and any monic positive-degree presentation polynomial $f$ over $\mathbb F_p$, reduce and evaluate these data in $\mathbb F_p[z]/(f)$ and form the actual auxiliary resultant $R$ at common homogenizing degree $2^{|C_{\mathrm{gates}}|+1}$. Then
--   $$
--   L(\operatorname{sample}(C,\mathrm{parameters},b,p,f))
--   \iff\bigl(\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_{\epsilon}R\bigr)(0,0,0,0)=0.
--   $$
--   The language and hierarchy level are fixed across all characteristics, presentations and circuits. This computes the source resultant test itself; no image-dimension, good-sample or irreducibility assumption is needed merely to perform the test.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, actual resultant (5.3), printed p. 21; Theorem 6.4 and Lemma 6.5, printed pp. 25–26; finite-field power-basis implementation in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.generator_sampled_resultant_trailing_test_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho ((@Polynomial.ofFn ℤ _ (fun a b => Classical.propDecidable (a=b)) b (fun r : Fin b => (xs[j*b+r.val]?).getD 0)))
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            L (pairWord x (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                MvPolynomial.eval (fun _ => (0:AdjoinRoot f)) (nestedTrailing [0,1,2] R)=0 := by sorry
