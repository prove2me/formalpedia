-- Prove2me | Theorems.hex_8c.hex_4b.Thm_APSCounting893_Main_uniform_matrix_determinant_coefficient_access
-- name    : APSCounting893.Main.uniform_matrix_determinant_coefficient_access
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:33:16.653684+00:00
-- url     : https://prove2.me/theorems/8c4b37e5-09fc-52e7-a18a-5fe77826bb11
-- title:
--   Uniform determinant access through explicit arithmetic leaves
-- statement:
--   Let $x$ range over finite binary words. Let $n(x)\le |x|$ be polynomial-time computable in binary, and let
--   $$A(x)=(M(x,r,c))_{0\le r,c<n(x)}$$
--   be rational matrices. A rational-pair input family $v(x,a)$ supplies the following explicit arithmetic leaves. Decode the address $a$ as a framed tuple code $t$ followed by an index $q$. If $n=n(x)=0$, its value is one. Otherwise put $d_r=\lfloor t/n^r\rfloor\bmod n$. For $q<n^2$, write $r=\lfloor q/n\rfloor$, $s=q\bmod n$: the leaf is $(d_s-d_r)/(s-r)$ when $r<s$, and one otherwise. For $q\ge n^2$, put $r=(q-n^2)\bmod n$: the leaf is $M(x,r,d_r)$.
--
--   Assume the full input bit language is at counting level $j$, all supplied denominators are positive, and there are constants $c,d$ such that the numerator and denominator bit lengths of every leaf satisfy the same bound
--   $$2^{c(|x|+1)^d},$$
--   independently of its address. Then one rational-pair output family $\rho$ has
--   $$\rho(x)=\det A(x),\qquad \operatorname{Bits}(\rho)\in C_{j+8895}P.$$
--   Its denominators are positive, and its numerator and denominator bit lengths have an exponential-polynomial bound depending only on $|x|$. These conclusions include the empty matrix.
--
--   The explicit leaves contain only matrix entries and small rational tuple weights. This uniform determinant construction supplies Jacobian determinant evaluation in the normalized resultant calculation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), specifically the determinant expansion on p. 38, https://arxiv.org/pdf/2602.17904. Equivalent arithmetic indexing of the Leibniz expansion using Vandermonde-normalized tuple weights, combined with verified uniform rational-formula bit evaluation. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_matrix_determinant_coefficient_access
    (n : Word → ℕ) (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=
      let N:=n x
      if N=0 then 1
      else if q < N*N then
        let a:=q/N
        let b:=q%N
        if a<b then
          (((t/N^b%N : ℕ) : ℚ)-(t/N^a%N : ℕ))/((b : ℚ)-a)
        else 1
      else
        let a:=(q-N*N)%N
        M x a (t/N^a%N)) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8895) (RationalOutputBitLanguage rho) ∧
      (∀ x,0<(rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=(Matrix.of (fun i k : Fin (n x)=>M x i.val k.val)).det := by sorry
