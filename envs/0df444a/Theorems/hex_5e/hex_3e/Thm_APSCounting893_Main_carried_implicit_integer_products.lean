-- Prove2me | Theorems.hex_5e.hex_3e.Thm_APSCounting893_Main_carried_implicit_integer_products
-- name    : APSCounting893.Main.carried_implicit_integer_products
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:53:16.523233+00:00
-- url     : https://prove2.me/theorems/5e3e5671-a9a6-4ff6-a2f8-cbcb407f8495
-- title:
--   Implicit products preserve earlier integer values at a fixed counting level
-- statement:
--   Let $F$ have binary-bit access at counting level $j$ and a uniform exponential binary-length bound. For fixed polynomial index width $r(x)=a(|x|+1)^b$, there is a natural-valued family $G$ at one fixed counting level such that
--   $$
--   G(1x)=F(x),\qquad
--   G(0x)=\prod_{i<2^{r(x)}}F\bigl(\operatorname{frame}(x)\operatorname{lowbits}_{r(x)}(i)\bigr).
--   $$
--   Its bit language lies at level $j+1063$, and its values satisfy another uniform exponential binary-length bound.
--
--   This form of iterated multiplication retains all earlier values while adding the products. It supports successive arithmetic layers through one common oracle and charges the leading zero index digits explicitly. The construction uses unit padding, so that the two tagged branches may share a single polynomial index clock.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Corollary 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Oracle-data-preserving formulation for fixed-depth implicit arithmetic in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.carried_implicit_integer_products (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length≤2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+1063) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length≤2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::x)=(∏ i : Fin (2^polyBound a b x.length),F (Turing.MultiTapeTM.frame x++Cslib.BitString.lowBits (polyBound a b x.length) i.val))) := by sorry
