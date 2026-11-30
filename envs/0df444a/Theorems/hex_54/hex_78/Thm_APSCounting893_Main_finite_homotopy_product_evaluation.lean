-- Prove2me | Theorems.hex_54.hex_78.Thm_APSCounting893_Main_finite_homotopy_product_evaluation
-- name    : APSCounting893.Main.finite_homotopy_product_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:14:01.575206+00:00
-- url     : https://prove2.me/theorems/547870d4-c661-4a57-8785-108089f26d1b
-- title:
--   Uniform evaluation of the complete weighted finite homotopy product
-- statement:
--   Let $F$ be a positive rational-node oracle whose bit language belongs to counting level $j$, with uniform exponential representation heights. Suppose ordinary polynomial-time machines give an outer count $N$, base exponent $e$, tuple counts $c_k$, suffix multiplicities $s_k$, and addresses of a base node and factor nodes. There is one positive oracle $G$, with uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+17760}P,\qquad G(1^6x)=F(x).$$
--   Writing $v_F$ for actual rational-node values, its designated node gives
--   $$v_G(x)=v_F(b_x)^{e_x}\prod_{k<N_x}
--   \left(\prod_{t<c_{x,k}}v_F(f_{x,k,t})\right)^{s_{x,k}}.$$
--
--   The construction computes all finite products and multiplicities from their binary native indices, including zero counts and empty products. With the computed canonical factor nodes and degree metadata, this is the finite homotopy product used before interpolation and final truncation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42), constructing the product of evaluated homotopy factors with tuple multiplicities and suffix-degree powers; see Lemma 3.1 for uniform arithmetic products. https://arxiv.org/pdf/2602.17904. Implements the finite product in the coefficient algorithm used by STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.finite_homotopy_product_evaluation
    (F N exponent : Word → ℕ) (count suffix : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hExponent : ComputableTidilyInPolyTime exponent encBits encNat)
    (hCount : ComputableTidilyInPolyTime count (encPair encBits encNat) encNat)
    (hSuffix : ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17760) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        rationalNodeValue F (base x)^(exponent x)*
          ∏ k : Fin (N x),
            (∏ t : Fin (count (x,k.val)),rationalNodeValue F (factor (x,(k.val,t.val))))^
              (suffix (x,k.val)) := by sorry
