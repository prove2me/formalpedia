-- Prove2me | Theorems.hex_b3.hex_e0.Thm_APSCounting893_Main_sampled_resultant_coefficient_formula
-- name    : APSCounting893.Main.sampled_resultant_coefficient_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:28:49.666137+00:00
-- url     : https://prove2.me/theorems/b3e09535-13a9-5a75-8337-191d91fc885b
-- title:
--   Actual specialized resultant input coefficients from the encoded circuit and samples
-- statement:
--   Fix an ordinary polynomial-time integer function $K$ on binary input words. There are a total positive rational-node oracle $G$ and an ordinary polynomial-time address machine $S$ with
--   $$\operatorname{Bits}(G)\in C_{45403}P,$$
--   and uniform exponential representation heights. Let $I$ be any reduced rational circuit, let $\theta$ be its integer sample tuple, and put $x=\operatorname{encodeSample}(I,\theta)$ and $B=2^{g+1}+2$, where $g$ is the gate count. For any $a,t\ge0$, specialize the four actual auxiliary variables to
--   $$v_i=(a+1)^{K(x)^i},\qquad i=0,1,2,3.$$
--   Let $U_k(v)$ be any one of the actual specialized perturbed graph or affine-line equations, or the actual final quadratic separating form. If $e_i=\lfloor t/B^i\rfloor\bmod B$, then
--   $$v_G(S(\operatorname{frame}(x)\operatorname{bits}(a),k,t))=[Z^e]U_k(v).$$
--
--   The construction obtains the original polynomial coefficients from the encoded circuit and all scalar sample coordinates from the same input word. It computes the auxiliary powers internally by uniform arithmetic products, even when their binary expansions are exponentially long. No separate coefficient table, scalar-value oracle or auxiliary-power oracle is assumed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1), (4.4), (5.2)–(5.3), printed pp. 16, 20–21; Section 6.1, prescribed homogenizing degrees; Theorem 6.4 proof, printed pp. 25–26, the CH coefficient oracle for the actual input forms with four auxiliary variables. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The positive integer specialization is the Kronecker grid used for four-variable coefficient extraction.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.sampled_resultant_coefficient_formula (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ)
        (k : Fin (I.n+(I.n+1)+1)) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^(I.C.gates.length+1)+2
        let v : Fin 4 → ℚ:=fun i=>((a+1 : ℕ) : ℚ)^((K x)^i.val)
        let s:=rationalSampleCoordinates I theta
        let forms : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) (MvPolynomial (Fin 4) ℚ):=Fin.lastCases (auxiliaryHForm s.2.2)
          (auxiliaryPerturbedEquation
            (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
            s.1 s.2.1 I.homogenizingDegrees)
        rationalNodeValue G (source (frame x++a.bits,(k.val,t)))=
          (MvPolynomial.map (MvPolynomial.eval v) (forms k)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin (I.n+(I.n+1)+1)=>t/B^i.val%B)) := by sorry
