-- Prove2me | Theorems.hex_79.hex_0b.Thm_HILL_PRG_lemma_6_1
-- name    : HILL.PRG.lemma_6_1
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T22:46:18.50844+00:00
-- url     : https://prove2.me/theorems/790b9be3-6dc4-4e6b-851e-a4b6ce28ba39
-- title:
--   Lemma 6.1 — the hidden bit on 𝒯 is pseudorandom
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$ be a one-way function, and let $h$ be a universal hash family with input length $n$ and output length $n+\lceil\log 2n\rceil$ as in (6.2). Let
--
--   $$
--   \mathcal T=\{\langle x,i\rangle\in\{0,1\}^n\times\{0,\dots,n-1\}:\ i\le\tilde D_f(f(x))\},
--   $$
--
--   and let $f'(x,i,r)=\langle f(x),\,h_r(x)_{1..i+\lceil\log 2n\rceil},\,i,\,r\rangle$ as in (6.3). Let $W=\langle\tilde X,\tilde I\rangle\in_U\mathcal T$, $R\in_U\{0,1\}^{p(n)}$, $Y\in_U\{0,1\}^n$, and $\beta\in_U\{0,1\}$. Then
--
--   $$
--   \langle f'(W,R),\ \tilde X\odot Y,\ Y\rangle\ \approx_c\ \langle f'(W,R),\ \beta,\ Y\rangle .
--   $$
--
--   The paper proves this from the Goldreich–Levin hidden-bit theorem (Propositions 4.1/4.2) together with a hashing argument. The inverter guesses the index $i$ and the last $\lceil\log 2n\rceil$ hash bits; the first $i$ hash bits are close to uniform.
--
--   **Formalization Note** The two laws are written inline as `lawOn` over $\mathcal T\times\{0,1\}^{p(n)}\times\{0,1\}^n$ (and $\times\{0,1\}$), with the fixed-width encoding of `encodeOut64`: padded $f(x)$, padded hash prefix, unary index, key, then the bit, then $y$. The statement holds against distinguishers with any polynomially bounded integer advice. Lemma 6.5 needs this, because its reduction carries an approximation of $p_n$ as advice. One-wayness is against uniform inverters, and the inverter can guess the advice value.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, p. 1385, (6.1)–(6.3) and Lemma 6.1; Propositions 4.1/4.2 p. 1376; https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions

namespace HILL.PRG

/-- Lemma 6.1: on the restricted set 𝒯, the hidden bit X̃ ⊙ Y is computationally
indistinguishable from a uniform bit given f′(W,R) and Y, even with polynomial advice. -/
theorem lemma_6_1 (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (h : HashFamily) (hh : h.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (a : ℕ → ℕ) (ha : IsPoly a) :
    CompIndist a (fun n => F.ℓ n + h.outLen n + n + h.keyLen n + 1 + n)
      (fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2))
      (fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) := by sorry

end HILL.PRG
