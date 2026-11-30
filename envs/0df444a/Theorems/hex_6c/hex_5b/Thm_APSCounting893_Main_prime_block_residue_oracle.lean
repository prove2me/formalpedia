-- Prove2me | Theorems.hex_6c.hex_5b.Thm_APSCounting893_Main_prime_block_residue_oracle
-- name    : APSCounting893.Main.prime_block_residue_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:10.878062+00:00
-- url     : https://prove2.me/theorems/6c5b5683-2a02-5b04-a0bf-1a87803c1de4
-- title:
--   Finite prime-block product residues retaining preceding oracle values
-- statement:
--   Let $E$ be a total natural-number family with graph in $C_jP$ and output bit-length bound $c(|x|+1)^d$. For an offset $o$, width $w$, and block index $i$, let
--   $$
--   A_{o,w,i}=\prod_{r=0}^{w-1}E(0\operatorname{bits}(o+iw+r+1)).
--   $$
--   There is one total family $H$ whose graph belongs to $C_{j+63}P$, with global output bit-length bound $(1+c)(|x|+1)^{\max(1,d)}$. It retains every preceding value through $H(0x)=E(x)$ and returns $A_{o,w,i}\bmod p$ on its specified product-tag input for every prime $p$.
--
--   These are actual finite products, including the empty product when $w=0$. No primality condition on the values of $E$ is needed for this arithmetic statement. When $E$ is the verified prime-rank selector, these products are the auxiliary prime moduli for the CRT-to-binary conversion. The same graph supplies their residues and all earlier values.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, prime-coordinate multiplication and Theorem 4.1 proof, pp. 9–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The uniform implicit product and retained-value interface formalized here implements the auxiliary prime products for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_block_residue_oracle (E : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage E))
    (hE : ∀ x,(E x).bits.length ≤ polyBound c d x.length) :
    ∃ H : Word → ℕ,AtCHLevel (j+63) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (1+c) (max 1 d) x.length) ∧
      (∀ x,H (false::x)=E x) ∧
      (∀ offset width i p : ℕ,p.Prime →
        H (true::pairWord (false::false::pairWord offset.bits
          (pairWord width.bits i.bits)) p.bits)=
          auxiliaryPrimeBlock (fun k => E (false::k.bits)) offset width i%p) := by sorry
