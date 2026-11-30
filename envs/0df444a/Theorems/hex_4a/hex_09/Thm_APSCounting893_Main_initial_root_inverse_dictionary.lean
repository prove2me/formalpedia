-- Prove2me | Theorems.hex_4a.hex_09.Thm_APSCounting893_Main_initial_root_inverse_dictionary
-- name    : APSCounting893.Main.initial_root_inverse_dictionary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:51:19.386219+00:00
-- url     : https://prove2.me/theorems/4a09a2c8-7c24-4bba-bcc4-46e890f6aee5
-- title:
--   One uniform oracle for actual initial roots and inverse-Jacobian entries
-- statement:
--   Let $F$ be any natural-number oracle with bit language at counting level $j$ and uniform exponential representation heights. Suppose the initial-system dimension, selected integer roots with a native bound, interval parameters, and requested matrix row and column are uniformly polynomial-time computable on binary inputs.
--
--   There is one oracle $G$, with positive rational-node denominators and uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+28778}P,\qquad G(1^{13}x)=F(x).$$
--   Its root-coordinate nodes represent the actual coefficients below the leading coefficient of the monic selected-root polynomial:
--   $$\operatorname{value}_G(1\,\operatorname{frame}(x)\operatorname{bits}(i))
--   =[T^i]\prod_l(T-r_l(x)).$$
--   For the actual initial system on pairwise disjoint finite rational sets, the inverse-entry nodes represent
--   $$\operatorname{value}_G(0x)=(J^{-1})_{ik}$$
--   whenever the native row, column and interval-selection data match that entry and the selected roots belong to the corresponding sets.
--
--   Both views belong to the same total oracle and retain the original data. This supplies the actual initial coefficient-vector root and actual inverse Jacobian needed together in the normalized homotopy.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4, printed pp. 34–35 (PDF pp. 36–37), which computes the actual initial root and inverse Jacobian from the selected interval roots; see also Definitions 5.5 and 5.8 for their joint use in homotopy normalization, https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.initial_root_inverse_dictionary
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
    (hRootBound : ∀ x t,t < m x+1 → roots (x,t) ≤ bound x) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+28778) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 13 true++x)=F x) ∧
      (∀ (x : Word) (i : Fin (m x+1)),
        rationalNodeValue G (true::(frame x++i.val.bits))=
          initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)) i) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k) (i k : Fin (m x+1)),
        row x=i.val → col x=k.val → q x < d x+1 →
        roots (x,k.val)=s x+q x+1 → A k=Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)) →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (false::x)=J⁻¹ i k := by sorry
