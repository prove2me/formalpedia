-- Prove2me | Theorems.hex_6f.hex_d3.Thm_APSCounting893_Main_uniform_initial_system_data
-- name    : APSCounting893.Main.uniform_initial_system_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:19:46.195227+00:00
-- url     : https://prove2.me/theorems/6fd37226-04b5-59c8-b48f-209d2f947989
-- title:
--   Uniform computation of the canonical initial roots and inverse Jacobian
-- statement:
--   Let $F$ be a natural-number oracle whose bit language belongs to counting level $j$, with uniform exponential representation heights. Suppose the dimension $n=m+1$, positive degrees $d_i$, selected tuple code, and requested matrix row and column are given by ordinary polynomial-time machines on binary words.
--
--   There is a total oracle $G$ and an ordinary polynomial-time tuple-count machine such that
--   $$\operatorname{Bits}(G)\in C_{j+28778}P,\qquad G(1^{13}x)=F(x).$$
--   All rational-node denominators are positive and representation heights are uniformly exponential. On valid inputs with $n\le |x|$, the tuple count is exactly $\prod_{i<n}d_i$.
--
--   For a valid mixed-radix tuple with coordinates $a_i\in\{0,\ldots,d_i-1\}$, define the actual degree blocks and selected integers by
--   $$e_i=\sum_{k<i}d_k,\qquad A_i=\{e_i+1,\ldots,e_i+d_i\},\qquad r_i=e_i+a_i+1.$$
--   The root nodes of $G$ equal the actual coefficients of the monic polynomial $\prod_i(T-r_i)$, which are the coordinates of the initial-system root. Its inverse-entry nodes equal the entries of the actual inverse Jacobian of the initial equations at that root.
--
--   Only the native degree and tuple data are required: the construction computes the selected integers, interval offsets and inverse-Jacobian data. This supplies the canonical initial data used in the uniform homotopy normalization.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, cumulative offsets before Lemma 5.2, printed p. 33 (PDF p. 35), and Lemma 5.4, printed pp. 34–35 (PDF pp. 36–37), computing selected initial roots and inverse Jacobians from their degree-block indices. https://arxiv.org/pdf/2602.17904. These are the initial data in Definition 5.8 and the resultant coefficient construction used by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_initial_system_data
    (F m T row col : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hCol : ComputableTidilyInPolyTime col encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G count : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+28778) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 13 true++x)=F x) ∧
      ComputableTidilyInPolyTime count encBits encNat ∧
      (∀ x,m x+1 ≤ x.length → count x=∏ i : Fin (m x+1),degree (x,i.val)) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val)),
        let a:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun k=>degree (x,k)
        let r : Fin (m x+1) → ℚ:=fun i=>((degreeOffset d i.val+(a i).val+1 : ℕ) : ℚ)
        let A : Fin (m x+1) → Finset ℚ:=fun i=>degreeInitialSet d i.val
        (∀ i : Fin (m x+1),
          rationalNodeValue G (true::(frame x++i.val.bits))=initialRootCoordinates r i) ∧
        ∀ (i k : Fin (m x+1)),row x=i.val → col x=k.val →
          let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun u v=>
            MvPolynomial.eval (initialRootCoordinates r) (MvPolynomial.pderiv v (initialAffineSystemEquation (A u))))
          rationalNodeValue G (false::x)=J⁻¹ i k := by sorry
