-- Prove2me | Theorems.hex_ae.hex_53.Thm_APSCounting893_Main_explicit_interval_initial_jacobian_inverse_access
-- name    : APSCounting893.Main.explicit_interval_initial_jacobian_inverse_access
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:42:02.930231+00:00
-- url     : https://prove2.me/theorems/ae53a96b-14c2-54a7-9f7c-732f3b9ca1bb
-- title:
--   Fully explicit inverse initial-Jacobian computation for integer intervals
-- statement:
--   Let $F$ be any natural-number oracle whose bit language is at counting level $j$ and whose representations have uniform exponential height. Suppose the interval parameters, selected row and column, all selected integer roots, and a bound on the selected roots are computed uniformly in polynomial time on binary inputs.
--
--   There is one oracle $G$, with positive rational-node denominators and uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+27707}P,\qquad G(1^{10}x)=F(x).$$
--   For the actual initial system on $m(x)+1$ variables, let the finite rational sets $A_l$ be pairwise disjoint and let the native integer roots $r_l$ lie in $A_l$. Suppose the requested row and column are $i,k$, and the selected interval satisfies
--   $$A_k=\{s+1,\ldots,s+d+1\},\qquad 0\le q<d+1,\qquad r_k=s+q+1.$$
--   Then the designated output node represents the actual entry
--   $$(J^{-1})_{ik},$$
--   where $J$ is the actual initial-system Jacobian at the coefficient vector of the selected monic root polynomial.
--
--   Both the numerator coefficient and the exact denominator product are computed. Their inputs are native integer root and interval data; no numerator-coefficient oracle, denominator-product identity, or inverse-Jacobian oracle is assumed. The original oracle $F$ is retained for subsequent stages.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and Lemmas 5.2–5.4, printed pp. 33–35 (PDF pp. 35–37), particularly the explicit initial-root and inverse-Jacobian computation, with Lemmas 3.5–3.6 and the fixed-depth rational simulation in Lemma 6.1, https://arxiv.org/pdf/2602.17904. The explicit counting-level increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.explicit_interval_initial_jacobian_inverse_access
    (F m d s q row col bound : Word → ℕ) (roots : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hrow : ComputableTidilyInPolyTime row encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hBound : ComputableTidilyInPolyTime bound encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hRootBound : ∀ x t,t < m x → roots (x,(if t < col x then t else t+1)) ≤ bound x) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27707) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 10 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        row x=i.val → col x=k.val → q x < d x+1 →
        roots (x,k.val)=s x+q x+1 → A k=Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)) →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by sorry
