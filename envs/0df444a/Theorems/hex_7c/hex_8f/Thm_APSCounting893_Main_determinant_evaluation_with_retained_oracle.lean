-- Prove2me | Theorems.hex_7c.hex_8f.Thm_APSCounting893_Main_determinant_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.determinant_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:28:50.683568+00:00
-- url     : https://prove2.me/theorems/7c8f8e46-21a2-5fcc-835f-d28213ebf45d
-- title:
--   Uniform determinant evaluation retaining its input oracle
-- statement:
--   Let $F$ be a natural dictionary with full output bit language in $C_jP$, positive rational-node denominators and a common exponential-polynomial output bit-length bound. Let the matrix dimension $n(x)\le |x|$ and the entry-node query constructor be polynomial-time computable. Define the actual rational matrix
--   $$M_x(a,b)=\operatorname{value}_F(\operatorname{entry}(x,a,b)).$$
--
--   There is a natural dictionary $G$, with full bit language in $C_{j+8884}P$, positive rational-node denominators and a common exponential-polynomial bit-length bound, satisfying
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))=\det M_x,\qquad
--   G(11111z)=F(z).$$
--   The node encoding is explicit in the formal statement. The empty determinant is included.
--
--   This evaluates the actual Jacobian determinant in the source's constant-depth construction and preserves the preceding coefficient, point and derivative data for subsequent arithmetic.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10 and its determinant expansion, printed pp. 37–38 (PDF pp. 39–40), and Section 6.1, printed pp. 42–43, https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.determinant_evaluation_with_retained_oracle
    (F n : Word → ℕ) (entry : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hEntry : ComputableTidilyInPolyTime entry (encPair encBits (encPair encNat encNat)) encBits)
    (hN : ∀ x,n x ≤ x.length) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+8884) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 5 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        (Matrix.of (fun a b : Fin (n x)=>rationalNodeValue F (entry (x,(a.val,b.val))))).det := by sorry
