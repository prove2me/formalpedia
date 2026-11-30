-- Prove2me | Theorems.hex_81.hex_53.Thm_APSCounting893_Main_uniform_bit_from_auxiliary_quotient
-- name    : APSCounting893.Main.uniform_bit_from_auxiliary_quotient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:26.092909+00:00
-- url     : https://prove2.me/theorems/81539914-e5d3-5434-8510-995280d05324
-- title:
--   Uniform bit recovery from an auxiliary quotient and modular data
-- statement:
--   Let a short graph oracle $H$ lie at counting level $j$. On promised inputs $x$, suppose it supplies $X(x)\bmod p$ at every odd prime and $Q(x)\bmod p$ at every prime. The residue source queries, the requested shift $s=N(x)$, and a height bound $B(x)$ are ordinary polynomial-time computations. Assume $X(x)<2^{B(x)}$, $s\le B(x)$, and the exact auxiliary-quotient correction rule
--   $$
--   \left\lfloor\frac{X(x)}{2^s}\right\rfloor
--   =\begin{cases}Q(x)-1&X(x)<Q(x)2^s,\\Q(x)&\text{otherwise.}\end{cases}
--   $$
--   Then one language at level $j+168$ returns the $s$-th binary bit of $X(x)$ on its computation branch. Its carry branch retains every bit of every value of $H$. The level and all machines are chosen before the input.
--
--   This is the bit-recovery step of CRT-to-binary conversion. The correction rule is supplied by the separate auxiliary quotient-approximation theorem. Modular powering computes the comparison operands without writing out $2^s$, and all promises are used only for correctness.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Parity-after-correction implementation of the same bit-recovery step for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_bit_from_auxiliary_quotient (H X Q N B : Word → ℕ) (Good : Word → Prop) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (deltaX deltaQ : Word × ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdQ : ComputableTidilyInPolyTime deltaQ (encPair encBits encNat) encBits)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hresX : ∀ x,Good x → ∀ p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hresQ : ∀ x,Good x → ∀ p,p.Prime → H (deltaQ (x,p))=Q x%p)
    (hBound : ∀ x,Good x → X x<2^B x)
    (hShift : ∀ x,Good x → N x≤B x)
    (hCorrect : ∀ x,Good x → X x/2^N x=if X x<Q x*2^N x then Q x-1 else Q x) :
    ∃ L : Language,AtCHLevel (j+168) L ∧
      (∀ x,Good x → (L (false::x) ↔ (X x).testBit (N x)=true)) ∧
      (∀ q k,L (true::true::naturalBitQuery (true::true::true::true::true::true::false::true::q) k) ↔
        (H q).testBit k=true) := by sorry
