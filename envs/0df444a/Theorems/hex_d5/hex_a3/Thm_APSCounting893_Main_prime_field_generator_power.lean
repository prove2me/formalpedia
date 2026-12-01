-- Prove2me | Theorems.hex_d5.hex_a3.Thm_APSCounting893_Main_prime_field_generator_power
-- name    : APSCounting893.Main.prime_field_generator_power
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:10:28.343471+00:00
-- url     : https://prove2.me/theorems/d5a3ba61-e6c2-53a7-8823-b3fc3b07fe94
-- title:
--   Uniform binary-exponent powers in finite-field power-basis representations
-- statement:
--   There is one polynomial-time finite binary computation $P$ for powers of the residue-class generator in the supported coefficient representation.
--
--   For every binary prime $p$, monic positive-degree polynomial $f\in\mathbb F_p[Z]$ of degree $d$, and exponent $e$ given in binary, the computation returns exactly
--   $$
--   P(p,f,e)=
--   \bigl(\operatorname{coeff}_i(Z^e\bmod f)\bigr)_{0\le i<d}.
--   $$
--   The characteristic and the coefficients are encoded in binary, and every output coordinate is the canonical integer residue in $[0,p)$. The exponent is unrestricted; the algorithm runs in time polynomial in its bitlength and the actual input-list lengths.
--
--   For irreducible $f$, this computes powers of the actual finite-field generator. The same result holds for every monic positive-degree modulus, including the exponent-zero case.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its proof, printed p. 15 (PDF p. 17), and Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: power-basis finite-field arithmetic and reduction modulo the defining polynomial. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This theorem formalizes the single-generator multiplication step of that representation.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_field_generator_power :
    ∃P:ℕ × (List ℕ × ℕ) → List ℕ,
      ComputableTidilyInPolyTime P
        (encPair encNat (encPair (encList encNat) encNat)) (encList encNat) ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)) (e:ℕ),
        f.Monic → 0 < f.natDegree →
        P (p,((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val),e))=
          (List.range f.natDegree).map (fun i=>((Polynomial.X^e%ₘ f).coeff i).val) := by sorry
