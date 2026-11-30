-- Prove2me | Theorems.hex_cb.hex_23.Thm_APSCounting893_Main_initial_affine_equation_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.initial_affine_equation_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:55:38.435757+00:00
-- url     : https://prove2.me/theorems/cb237908-1c4c-4f26-aa83-9846c89b2a9b
-- title:
--   Uniform evaluation of the actual interval initial-system equation
-- statement:
--   Let $F$ be a rational-node oracle whose natural-number bit language lies at counting level $j$, with positive denominators and uniformly exponentially bounded representation heights. Suppose the dimension $n(x)$, interval parameters $s(x),d(x)$, and addresses of the point coordinates are uniformly computable in polynomial time on binary inputs.
--
--   There is one oracle $G$, again with positive denominators and uniformly exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+22199}P,\qquad G(1^7x)=F(x).$$
--   Whenever the supplied nodes represent a rational point $z\in\mathbb Q^{n(x)}$, its designated output is the actual initial-system equation value
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =\prod_{b=0}^{d(x)}
--   \left((s(x)+b+1)^{n(x)}
--   +\sum_{i=0}^{n(x)-1}(s(x)+b+1)^i z_i\right).$$
--
--   The product is the evaluation of the polynomial defined from the finite rational interval $\{s(x)+1,\ldots,s(x)+d(x)+1\}$. This provides the initial-system part of the homotopy evaluation directly from its defining linear factors, while retaining access to the original coordinate oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and the initial forms in Lemma 5.2, printed p. 33 (PDF p. 35), and Lemma 5.10 proof, printed p. 37 (PDF p. 39): the homotopy circuit computes the initial polynomials directly from their defining products of linear forms. https://arxiv.org/pdf/2602.17904. The explicit counting-level increase and retained dictionary implement this construction for the APS resultant coefficient proof, STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.initial_affine_equation_evaluation_with_retained_oracle
    (F n d s : Word → ℕ) (source : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22199) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ (x : Word) (z : Fin (n x) → ℚ),
        (∀ i : Fin (n x),rationalNodeValue F (source (x,i.val))=z i) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval z (initialAffineSystemEquation (Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)))) := by sorry
