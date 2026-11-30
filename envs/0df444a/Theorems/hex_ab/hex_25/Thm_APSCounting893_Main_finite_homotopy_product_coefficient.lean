-- Prove2me | Theorems.hex_ab.hex_25.Thm_APSCounting893_Main_finite_homotopy_product_coefficient
-- name    : APSCounting893.Main.finite_homotopy_product_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:23.189159+00:00
-- url     : https://prove2.me/theorems/ab2572c4-b46b-4b1a-b2d4-afcdc9fe4436
-- title:
--   Uniform coefficient access for the actual finite homotopy product
-- statement:
--   Let $F$ be a positive rational-node oracle with bit language at level $j$ and uniform exponential representation heights. Native polynomial-time machines supply the dimension $N$, positive degrees $d_i$, a common factor-degree bound $K$, requested coefficient index $q$, and addresses of evaluated base and factor nodes.
--
--   There is a total positive oracle $G$, with uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+27711}P,\qquad G(1^{12}x)=F(x).$$
--   For valid inputs with $N+1\le|x|$, let $b$ have degree at most one and let every actual factor $f_{k,t}$ have degree at most $K$. Assume the supplied nodes at each positive integer $a$ give the actual values $b(a)$ and $f_{k,t}(a)$. Form the actual finite polynomial
--   $$P=b^{\prod_{i=1}^N d_i}\prod_{k=0}^{N-1}
--   \left(\prod_{t<\prod_{i=0}^{k}d_i}f_{k,t}\right)^{\prod_{i=k+2}^N d_i}.$$
--   Then the designated node computes
--   $$v_G(x)=[t^{q(x)}]P.$$
--
--   The construction computes the actual tuple counts and multiplicities and uses a proven finite degree bound to interpolate the whole product. Coefficients are extracted before the final truncation and evaluation at one in the resultant algorithm.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42): construct the finite homotopy product, bound its degree, interpolate its actual coefficients in t, and only then retain the required coefficients. Lemma 3.2 supplies univariate coefficient interpolation. https://arxiv.org/pdf/2602.17904. Implements this coefficient step for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.finite_homotopy_product_coefficient
    (F N K q : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27711) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=P.coeff (q x) := by sorry
