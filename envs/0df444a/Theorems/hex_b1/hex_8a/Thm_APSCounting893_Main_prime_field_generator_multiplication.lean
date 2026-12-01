-- Prove2me | Theorems.hex_b1.hex_8a.Thm_APSCounting893_Main_prime_field_generator_multiplication
-- name    : APSCounting893.Main.prime_field_generator_multiplication
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:01:53.127759+00:00
-- url     : https://prove2.me/theorems/b18a2f1f-f111-5100-95c0-04db8024f678
-- title:
--   Uniform power-basis multiplication by the finite-field generator
-- statement:
--   There is one polynomial-time finite binary computation $S$ for multiplication by the residue-class generator in the supported coefficient representation.
--
--   Let $p$ be any prime, let $f\in\mathbb F_p[Z]$ be monic of positive degree $d$, and let $r\in\mathbb F_p[Z]$ satisfy $\deg r<d$. Give $S$ the binary characteristic and the lists of canonical residues of the coefficients of $f$ and $r$. Its output is exactly the $d$-coordinate vector
--   $$
--   S(p,f,r)=
--   \bigl(\operatorname{coeff}_i((Zr)\bmod f)\bigr)_{0\le i<d},
--   $$
--   with each coordinate represented by its canonical integer residue in $[0,p)$.
--
--   When $f$ is irreducible this is multiplication by the actual generator of $\mathbb F_p[Z]/(f)$. The result also holds for every monic positive-degree modulus. It supplies a verified arithmetic step for succinct computations over the auxiliary extension fields.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its proof, printed p. 15 (PDF p. 17), and Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: power-basis finite-field arithmetic and reduction modulo the defining polynomial. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This theorem formalizes the single-generator multiplication step of that representation.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_field_generator_multiplication :
    ∃S:ℕ × (List ℕ × List ℕ) → List ℕ,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime S
        (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) ∧
      ∀ (p:ℕ) (hp:p.Prime) (f r:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree → r.natDegree < f.natDegree →
        S (p,((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val),
          (List.range (r.natDegree+1)).map (fun i=>(r.coeff i).val)))=
          (List.range f.natDegree).map (fun i=>(((Polynomial.X*r)%ₘ f).coeff i).val) := by sorry
