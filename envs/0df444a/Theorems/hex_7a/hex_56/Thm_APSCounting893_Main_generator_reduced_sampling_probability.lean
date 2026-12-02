-- Prove2me | Theorems.hex_7a.hex_56.Thm_APSCounting893_Main_generator_reduced_sampling_probability
-- name    : APSCounting893.Main.generator_reduced_sampling_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:51:02.593862+00:00
-- url     : https://prove2.me/theorems/7a566980-4a22-5029-a349-507275b51b89
-- title:
--   The uniform CH resultant tester has finite-field sampling success at least 11/12
-- statement:
--   There is one total language $L$ in the Counting Hierarchy that supplies the finite-field sampled resultant test uniformly over all circuit inputs and coefficient presentations.
--
--   Let $C$ be a valid division-free rational circuit with $n>0$ variables and $n+1$ outputs, and let $F$ be an integer lift of its represented tuple. Let $p$ be prime and let $f$ be monic irreducible over $\mathbb F_p$. Reduce $F$ to $K=\mathbb F_p[z]/(f)$, and suppose its image closure over the actual algebraic closure of $K$ has dimension $n$. Put $D=2^{|C_{\mathrm{gates}}|+1}$, $N=2n+1$, and choose $M$ such that
--   $$
--   48(N+1)(2N+1)D^N\le M\le p^{\deg f}.
--   $$
--   Independently sample each of the $3n+1$ parameters from the first $M$ power-basis elements. Encode their base-$p$ digits as integer coordinate blocks and query $L$ at the actual circuit/sample/field word. Then
--   $$
--   \Pr[\,L(\mathrm{sample})\iff 0\in\overline{F(\overline K^{\,n})}^{\mathrm{Zar}}\,]\ge\frac{11}{12}.
--   $$
--   The language and counting level do not depend on the characteristic, presentation polynomial, circuit or sample. The coordinate-polynomial degree bound follows from the circuit and is not an input promise.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 6.2 equation (6.3) and sampling error allocation, printed pp. 24–25; Theorem 6.4 and Lemma 6.5, printed pp. 25–26; positive-characteristic and finite-field implementation in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.generator_reduced_sampling_probability :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
        (n : ℕ) (C : ArithmeticCircuit n) (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          let G := fun j => MvPolynomial.map (Int.castRingHom (AdjoinRoot f)) (F j)
          let delta := 2^(C.gates.length+1)
          ∀ M : ℕ,0<n → f.Monic → 0<M → M≤p^f.natDegree →
            48*((n+(n+1))+1)*(2*(n+(n+1))+1)*delta^(n+(n+1))≤M →
            RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
              (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j)))=
              ((n : ℕ∞) : WithBot ℕ∞) →
            let samples := fun theta : Fin (n+n+(n+1)) → Fin M =>
              (List.range ((List.ofFn (fun i : Fin (n+n+(n+1)) => (theta i).val)).length*f.natDegree)).map (fun j => Int.ofNat (((List.ofFn (fun i : Fin (n+n+(n+1)) => (theta i).val))[j/f.natDegree]?).getD 0 / p^(j%f.natDegree)%p))
            (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
              L (pairWord (Turing.MultiTapeTM.frame (C.encode++encodeList encodeInt (samples theta))++f.natDegree.bits)
                (encodeNat p++encodeList encodeNat
                  ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
                (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))} : ℝ) /
              (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ)≥(11:ℝ)/12 := by sorry
