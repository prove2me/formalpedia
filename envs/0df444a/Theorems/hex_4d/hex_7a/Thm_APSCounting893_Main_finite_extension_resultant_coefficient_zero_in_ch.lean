-- Prove2me | Theorems.hex_4d.hex_7a.Thm_APSCounting893_Main_finite_extension_resultant_coefficient_zero_in_ch
-- name    : APSCounting893.Main.finite_extension_resultant_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:48:16.452169+00:00
-- url     : https://prove2.me/theorems/4d7abb2e-60fd-524f-896b-e983fdacbd14
-- title:
--   Uniform finite-extension coefficient-zero access for the actual homogeneous resultant
-- statement:
--   Fix the number $k$ of retained auxiliary variables. Consider a uniformly encoded family of actual homogeneous systems whose coefficients lie in $\mathbb Z[z,t_1,\ldots,t_k]$. Assume native polynomial-time degree metadata and coefficient addresses, and a fixed Counting Hierarchy oracle for rational representations of input-form coefficients at integer Kronecker grid points. Assume the usual singly exponential oracle height bound with positive denominators. If coefficient polynomials have total degree at most $H$ and form degrees are $d_i>0$, choose the uniform grid radix $B$ so that
--   $$
--   H\sum_i\prod_{j\ne i}d_j<B.
--   $$
--   Then one Counting Hierarchy language answers every coefficient-zero query for the actual homogeneous resultant after reducing its integer coefficients modulo a supplied prime $p$ and sending the generator $z$ to its class modulo a supplied monic positive-degree polynomial $f$:
--   $$
--   [t^e]\operatorname{Res}(U_0,\ldots,U_N)\bmod(p,f)=0.
--   $$
--   The encoding explicitly delimits the original word, requested exponent and field presentation. The language and hierarchy level are fixed before all words, primes and extension presentations. Irreducibility of $f$ may be imposed to obtain a finite field; the conclusion also holds in the quotient algebra without that extra hypothesis. Coefficients are recovered over the rationals as integers before reduction, so unreduced denominators divisible by $p$ cause no problem.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 6.4, printed pp. 25–26, and finite-field coefficient access in Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf; Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–50, https://arxiv.org/abs/2602.17904.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.RingTheory.AdjoinRoot
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Turing.MultiTapeTM

theorem APSCounting893.Main.finite_extension_resultant_coefficient_zero_in_ch
    (k : ℕ) (F N D B : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z, (F z).bits.length ≤ 2^polyBound c h z.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        ∀ U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) (MvPolynomial (Fin (k+1)) ℤ),
          N x+1 ≤ x.length → k+1 ≤ x.length → 0 < B x →
          (∀ i, i ≤ N x → 0 < degree (x,i)) →
          (∀ i, i ≤ N x → degree (x,i) ≤ D x) →
          (∀ i, (U i).IsHomogeneous (degree (x,i.val))) →
          (∃ H : ℕ, (∀ i e, ((U i).coeff e).totalDegree ≤ H) ∧
            H * (∑ i : Fin (N x+1),
              ∏ q ∈ Finset.univ.erase i, degree (x,q.val)) < B x) →
          (∀ (a : Fin ((B x)^(k+1)+1)) (i : Fin (N x+1))
              (t : Fin ((D x+2)^(N x+1))),
            rationalNodeValue F (source (frame x++a.val.bits,(i.val,t.val))) =
              MvPolynomial.eval (fun v : Fin (k+1) =>
                ((a.val : ℚ)+1)^((B x)^v.val))
                (MvPolynomial.map (Int.castRingHom ℚ)
                  ((U i).coeff (Finsupp.equivFunOnFinite.symm
                    (fun v : Fin (N x+1) => t.val/(D x+2)^v.val%(D x+2)))))) →
          ∀ t : ℕ,
            (L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (MvPolynomial.map
                ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
                (MvPolynomial.optionEquivRight ℤ (Fin k)
                  (MvPolynomial.rename (_root_.finSuccEquiv k)
                    (homogeneousResultant (fun i : Fin (N x+1) => degree (x,i.val)) U)))).coeff
                  (Finsupp.equivFunOnFinite.symm
                    (fun i : Fin k => t/(B x)^i.val%B x)) = 0) := by sorry
