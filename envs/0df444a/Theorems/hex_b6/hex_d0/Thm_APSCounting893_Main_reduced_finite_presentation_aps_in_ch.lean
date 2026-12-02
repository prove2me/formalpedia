-- Prove2me | Theorems.hex_b6.hex_d0.Thm_APSCounting893_Main_reduced_finite_presentation_aps_in_ch
-- name    : APSCounting893.Main.reduced_finite_presentation_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:08:18.96664+00:00
-- url     : https://prove2.me/theorems/b6d0d729-a815-500f-acd1-1d3e8564dbbd
-- title:
--   Uniform CH decision of reduced integer-circuit APS over large finite-field presentations
-- statement:
--   There is one total language $L$ in the Counting Hierarchy with the following uniform reduced-case guarantee.
--
--   Let $p$ be prime, let $f$ be monic irreducible over $\mathbb F_p$, and put $K=\mathbb F_p[z]/(f)$. Let $C$ be a valid division-free rational circuit with $n>0$ variables and $n+1$ outputs, whose represented tuple admits an integer polynomial lift $F$. Reduce that lift to $K$. Suppose its image closure over the actual algebraic closure of $K$ has dimension $n$, and suppose
--   $$
--   p^{\deg f}\ge 2^{40(|\operatorname{encode}C|+1)^2}.
--   $$
--   Then
--   $$
--   L(\operatorname{encode}(C,p,f))\iff
--   0\in\overline{F(\overline K^{\,n})}^{\mathrm{Zar}}.
--   $$
--   The language and hierarchy level are independent of the characteristic, extension presentation and circuit. Expanded polynomial degree is not an input promise. This is the reduced-case algorithm used in the source proof before general input and output reduction.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 6.2 and equation (6.3), printed pp. 24–25; Theorem 6.4, Lemma 6.5 and Theorem 1.3 proof, printed pp. 25–26; finite-field extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.reduced_finite_presentation_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
        (n : ℕ) (C : ArithmeticCircuit n) (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          let G := fun j => MvPolynomial.map (Int.castRingHom (AdjoinRoot f)) (F j)
          0<n → f.Monic → 2^polyBound 40 2 C.encode.length≤p^f.natDegree →
            RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
              (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j)))=
              ((n : ℕ∞) : WithBot ℕ∞) →
            (L (pairWord C.encode (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
                (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))) := by sorry
