-- Prove2me | Theorems.hex_9b.hex_b0.Thm_APSCounting893_Main_uniform_crt_integer_comparison
-- name    : APSCounting893.Main.uniform_crt_integer_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:17:49.596474+00:00
-- url     : https://prove2.me/theorems/9bb0c4f3-0508-5775-9cfa-e41c1c136ccd
-- title:
--   Uniform comparison from actual CRT residues in one short graph
-- statement:
--   Let $C$ be one total polynomial-length integer graph in $C_jP$. Suppose native polynomial-time queries to $C$ give $F(w)\bmod p$ for every input $w$ and prime $p$. Let native maps $\lambda,\rho,B$ select two inputs and a basis bound, with
--   $$
--   F(\lambda(x)),F(\rho(x))<M_{B(x)},\qquad
--   M_B=\prod_{p\le B,\ p\text{ odd prime}}p.
--   $$
--   One language $L\in C_{j+161}P$ decides
--   $$
--   L(0x)\iff F(\lambda(x))<F(\rho(x)).
--   $$
--   It also retains each bit of every original short value $C(q)$ through a fixed tagged query map. All machines, hierarchy levels, and polynomial resource bounds precede every input.
--
--   This constructs actual CRT comparison from the residue graph alone. Basis products, cofactor inverses, dyadic sum bits, precision margins, and integer comparison are supplied by verified constructions; binary access to the unknown integers $F(w)$ is not assumed.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.3 and proof, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Explicit uniform counting-hierarchy implementation used toward Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_crt_integer_comparison (C F : Word → ℕ) (j a b : ℕ)
    (hC : AtCHLevel j (NaturalGraphLanguage C))
    (hshort : ∀ q,(C q).bits.length ≤ polyBound a b q.length)
    (delta : Word × ℕ → Word)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits encNat) encBits)
    (hres : ∀ w p,p.Prime → C (delta (w,p))=F w%p)
    (left right : Word → Word) (B : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hleft : ∀ x,F (left x)<crtOddPrimeProduct (B x))
    (hright : ∀ x,F (right x)<crtOddPrimeProduct (B x)) :
    ∃ L : Language,AtCHLevel (j+161) L ∧
      (∀ x,L (false::x) ↔ F (left x)<F (right x)) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::false::q) k) ↔
        (C q).testBit k=true) := by sorry
