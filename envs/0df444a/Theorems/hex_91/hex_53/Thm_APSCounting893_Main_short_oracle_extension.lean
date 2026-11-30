-- Prove2me | Theorems.hex_91.hex_53.Thm_APSCounting893_Main_short_oracle_extension
-- name    : APSCounting893.Main.short_oracle_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:09:49.572806+00:00
-- url     : https://prove2.me/theorems/9153f154-2de4-5a86-a0bd-cb9b8d763f84
-- title:
--   Recovering and retaining short values from a carried bit oracle
-- statement:
--   Let $R,F$ be total natural-number families with fixed polynomial output bit-length bounds. Assume $\operatorname{Graph}(R)\in C_jP$, and suppose a native polynomial-time domain map $\delta$ carries each bit query to $F$ as a zero or one value of $R$:
--   $$
--   R(\delta(\operatorname{BitQuery}(x,k)))=\mathbf1_{\operatorname{bit}_k(F(x))}.
--   $$
--   Then a total short-valued family $H$ satisfies
--   $$
--   \operatorname{Graph}(H)\in C_{j+3}P,
--   \qquad H(1x)=R(x),\qquad H(0x)=F(x).
--   $$
--   If the respective length bounds for $R,F$ are $e(|x|+1)^f$ and $c(|x|+1)^d$, a common bound for $H$ is $(e+c)(|x|+1)^{\max(f,d)}$. Thus one value graph provides both the new arithmetic data and recovered preceding values. This supports composing the uniform CRT stages while retaining a single preceding oracle.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, pp. 9–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. This auxiliary finite-bit recovery and tagging construction connects the successive CRT arithmetic stages used in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.short_oracle_extension (R F : Word → ℕ) (j c d e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage R))
    (hR : ∀ x,(R x).bits.length ≤ polyBound e f x.length)
    (hF : ∀ x,(F x).bits.length ≤ polyBound c d x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hcopy : ∀ x k,R (delta (naturalBitQuery x k))=
      if (F x).testBit k then 1 else 0) :
    ∃ H : Word → ℕ,AtCHLevel (j+3) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (e+c) (max f d) x.length) ∧
      (∀ x,H (true::x)=R x) ∧ (∀ x,H (false::x)=F x) := by sorry
