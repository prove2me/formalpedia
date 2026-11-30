-- Prove2me | Theorems.hex_84.hex_e1.Thm_APSCounting893_Main_uniform_residue_sequence_products
-- name    : APSCounting893.Main.uniform_residue_sequence_products
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:03.099798+00:00
-- url     : https://prove2.me/theorems/84e1729c-cd86-533f-9c76-ace039b88cb8
-- title:
--   Uniform products from short residue graphs preserve oracle data
-- statement:
--   Let $H$ be a natural-valued function with a graph at counting level $j$ and a fixed polynomial bound on its binary output length. Let $N(x)$ be computable in ordinary polynomial time, and let $F(x,i)$ be any natural-valued sequence. Suppose a polynomial-time query map into $H$ returns
--   $$
--   F(x,i)\bmod p
--   $$
--   for every promised input $x$, every odd prime $p$, and every $i<N(x)$. Then there is a short natural-valued oracle $R$, with graph at level $j+61$, returning
--   $$
--   \left(\prod_{i<N(x)}F(x,i)\right)\bmod p
--   $$
--   on the indicated tagged product queries. On its other tagged branch, $R$ retains every value of $H$. One polynomial bounds its output length on all words, including invalid queries.
--
--   The input promise is semantic and need not be decidable. No binary-access hypothesis on the possibly large factors is required: the construction applies the checked iterated-product procedure to their short residues. The empty sequence has product one. This is the modular iterated-multiplication step needed for the auxiliary half-factors in CRT-to-binary reconstruction.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemmas 4.2–4.3 and proof of Theorem 4.1, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform residue-graph interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_residue_sequence_products (H N : Word → ℕ) (F : Word → ℕ → ℕ)
    (Good : Word → Prop) (delta : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime delta (encPair encBits (encPair encNat encNat)) encBits)
    (hres : ∀ x p,Good x → p.Prime → p≠2 → ∀ i<N x,H (delta (x,(p,i)))=F x i%p) :
    ∃ R : Word → ℕ,
      AtCHLevel (j+61) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound (1+c) (max 1 d) x.length) ∧
      (∀ x,R (false::x)=H x) ∧
      (∀ x p,Good x → p.Prime → p≠2 →
        R (true::pairWord (false::false::pairWord x p.bits) p.bits)=
          (∏ i : Fin (N x),F x i.val)%p) := by sorry
