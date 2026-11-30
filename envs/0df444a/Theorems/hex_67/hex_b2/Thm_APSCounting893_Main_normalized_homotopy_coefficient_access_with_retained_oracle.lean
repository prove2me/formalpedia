-- Prove2me | Theorems.hex_67.hex_b2.Thm_APSCounting893_Main_normalized_homotopy_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.normalized_homotopy_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:10:34.701423+00:00
-- url     : https://prove2.me/theorems/67b20747-1eca-54d9-a36f-c651adbf5358
-- title:
--   Actual normalized homotopy coefficients from uniform source packets
-- statement:
--   Let $F$ be a positive rational-node oracle with natural-number bit language at counting level $j$ and uniform exponential representation heights. The dimension $n$, degree bound $d$, requested packed exponent and addresses of matrix, initial-system, target-system and parameter packets are native polynomial-time functions.
--
--   There is a positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+36589}P,\qquad G(1^{14}x)=F(x).$$
--   Fix actual initial sets $A_k$, target polynomials $V_k$, a shift $r$, scaling matrix $B$ and output row $i$. Assume $|A_k|\le d$ and $\deg V_k\le d$. Let $U_k$ be the actual initial equation defined by $A_k$, and form
--   $$Q_i(t,X)=\sum_kB_{ik}\big((1-t)U_k(X+r)+tV_k(X+r)\big).$$
--   Put $b=d+2$. For every grid index $0\le a\le b^{n+1}$, suppose the source packets at the framed query $(x,a)$ represent $B_{ik}$, the values of $U_k$ and $V_k$ at the shifted affine point, and the parameter $a+1$, where
--   $$z_k=(a+1)^{b^{k+1}}.$$
--   If $n+1\le|x|$, the requested joint exponent $e$ has all coordinates below $b$, and its packed code is $\sum_{k=0}^{n}e_kb^k$, then
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))=[t^{e_0}X_0^{e_1}\cdots X_{n-1}^{e_n}]Q_i.$$
--
--   This supplies actual coefficients of the normalized homotopy from its actual finite-grid source data, without assuming a normalized-system coefficient oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8, printed p. 36 (PDF p. 38), and Lemma 5.10 proof, printed p. 37 (PDF p. 39): the source first evaluates the shifted and scaled homotopy, then interpolates its actual coefficients. Kronecker interpolation is Lemma 3.3, printed p. 20 (PDF p. 22). https://arxiv.org/pdf/2602.17904. The explicit counting-level increase, joint parameter grid and retained oracle implement this step for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.normalized_homotopy_coefficient_access_with_retained_oracle
    (F n d E : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+36589) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 14 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (n x) → Finset ℚ)
        (V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length →
        (∀ k,(A k).card ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,e k < d x+2) →
        E x=(∑ k : Fin (n x+1),e k*(d x+2)^k.val) →
        (∀ a : Fin ((d x+2)^(n x+1)+1),
          let y:=frame x++a.val.bits
          let t:=(a.val : ℚ)+1
          let z : Fin (n x) → ℚ:=fun k=>t^((d x+2)^(k.val+1))
          (∀ k : Fin (n x),rationalNodeValue F (inverse (y,k.val))=B i k) ∧
          (∀ k : Fin (n x),rationalNodeValue F (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (n x),rationalNodeValue F (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue F (time y)=t) →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin (n x)=>MvPolynomial.X k.succ) (Q i)).coeff e := by sorry
