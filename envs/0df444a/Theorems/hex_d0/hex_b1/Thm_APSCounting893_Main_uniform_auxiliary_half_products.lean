-- Prove2me | Theorems.hex_d0.hex_b1.Thm_APSCounting893_Main_uniform_auxiliary_half_products
-- name    : APSCounting893.Main.uniform_auxiliary_half_products
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:58:40.973144+00:00
-- url     : https://prove2.me/theorems/d0b1482e-41c5-4e65-a6b2-8fbcc4d2b55f
-- title:
--   Products of auxiliary half-factors from modular data
-- statement:
--   Let $H$ be a short natural-valued oracle whose graph is at counting level $j$. Let $N(x)$ be computable in polynomial time. On promised inputs, suppose an ordinary polynomial-time query map into $H$ supplies $A(x,i)\bmod p$ for every odd prime $p$ and every $i<N(x)$, and each such $A(x,i)$ is odd. Then there is another short graph oracle at level $j+65$ supplying
--   $$
--   \left(\prod_{i<N(x)}\frac{A(x,i)+1}{2}\right)\bmod p
--   $$
--   for every odd prime $p$. It also retains every value of $H$ on the displayed carry branch. All output-length bounds are uniform over every input word.
--
--   This is the auxiliary half-factor multiplication used in CRT-to-binary conversion. The factors are computed from modular data; their possibly long binary expansions are not assumed available. The semantic promise need not be decidable, and the empty product is included.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; modular implementation interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_auxiliary_half_products (H N : Word → ℕ) (A : Word → ℕ → ℕ)
    (Good : Word → Prop) (delta : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits (encPair encNat encNat)) encBits)
    (hres : ∀ x p,Good x → p.Prime → p≠2 → ∀ i<N x,H (delta (x,(p,i)))=A x i%p)
    (hodd : ∀ x,Good x → ∀ i<N x,A x i%2=1) :
    ∃ (R : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+65) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (false::true::x)=H x) ∧
      (∀ x p,Good x → p.Prime → p≠2 →
        R (true::pairWord (false::false::pairWord x p.bits) p.bits)=
          (∏ i : Fin (N x),(A x i.val+1)/2)%p) := by sorry
