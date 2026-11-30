-- Prove2me | Theorems.hex_88.hex_0b.Thm_APSCounting893_Main_interval_initial_jacobian_inverse_entry_access_with_retained_oracle
-- name    : APSCounting893.Main.interval_initial_jacobian_inverse_entry_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:37:52.240255+00:00
-- url     : https://prove2.me/theorems/880bd7fc-bdcd-48c8-8e97-bf85af36a7c4
-- title:
--   Explicit interval queries for the actual inverse initial Jacobian
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, uniform exponential representation heights, and positive rational-node denominators. Suppose the dimension parameter $m(x)$, interval parameters $s(x),d(x)$, selected interval position $q(x)$, selected column, all selected integer roots, and the numerator-node address are uniformly polynomial-time computable on binary inputs.
--
--   There is one oracle $G$, with positive denominators and uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+26638}P,\qquad G(1^8x)=F(x).$$
--   For the actual initial system on $m(x)+1$ variables, let $A_l$ be pairwise disjoint finite rational sets and let the native selected roots $r_l$ satisfy $r_l\in A_l$. Suppose the selected column is $k$, and
--   $$A_k=\{s+1,\ldots,s+d+1\},\qquad 0\le q<d+1,\qquad r_k=s+q+1.$$
--   If the original numerator node represents
--   $$[T^i]\prod_{l\ne k}(T-r_l),$$
--   then the designated output node represents the actual entry
--   $$(J^{-1})_{ik},$$
--   where $J$ is the initial-system Jacobian at the actual selected coefficient-vector root.
--
--   The denominator factors are constructed explicitly by finite binary query machines. Their enumeration skips the chosen row and interval position, and its product is proved to equal the exact inverse-Jacobian denominator. No denominator-product identity or inverse-entry oracle is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 (disjoint integer intervals) and Lemma 5.4 (explicit inverse initial Jacobian), printed pp. 33–35 (PDF pp. 35–37), with the fixed-depth rational simulation in Lemma 6.1, printed pp. 42–43, https://arxiv.org/pdf/2602.17904. This instantiates the explicit inverse-entry arithmetic to the actual interval enumeration. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.interval_initial_jacobian_inverse_entry_access_with_retained_oracle
    (F m d s q col : Word → ℕ) (roots : Word × ℕ → ℕ) (source : Word → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        col x=k.val → q x < d x+1 → roots (x,k.val)=s x+q x+1 →
        A k=Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)) →
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (roots (x,l.val) : ℚ))).coeff i.val →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by sorry
