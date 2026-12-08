-- Prove2me | Theorems.hex_d9.hex_c7.Thm_DCPFourierNoGo_claim_4_4
-- name    : DCPFourierNoGo.claim_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:46.379888+00:00
-- url     : https://prove2.me/theorems/d9c7b05b-3b8c-58ca-b584-e2b7db641c8f
-- title:
--   Claim 4.4 — the digests fail to reconstruct a summary with probability at most $m n^{c+1}2^{\ell-n}$
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. Split $m=L\cdot s$ Fourier labels into $L$ blocks of $s$ coordinates, use $r$-bit Step-3 summaries and digests that keep the $n-\ell$ most significant bits of each label (Definition 4.2), where $\ell\le n$, $2^r\le n$ and $2^s\le n^c$. The paper's case is $r=\log n$, $s=c\log n$, $\ell=\lfloor2n/3\rfloor$. Then for $y$ uniform on $\mathbb Z_N^m$,
--
--   $$
--   \Pr_{y\leftarrow\mathbb Z_N^m}[y\in\mathrm{BAD}]\le m\,n^{c+1}\cdot2^{\ell-n},
--   $$
--
--   where $\mathrm{BAD}$ (Definition 4.3) is the event that some block summary differs from its reconstruction from the digests.
--
--   Differences from the source:
--   - generalization: L = m/(c log n) blocks of s = c log n coordinates and r = log n summary bits (tacitly integers) → arbitrary naturals L, s, r with m = L·s, 2^r ≤ n and 2^s ≤ n^c (c real); reason: when log n and c log n are integers, r = log n and s = c log n satisfy the hypotheses with equality, so the paper's case is covered
--   - generalization: ℓ = ⌊2n/3⌋ (Definition 4.2) → any shift ℓ ≤ n; reason: ⌊2n/3⌋ ≤ n; the paper's ℓ is one instance
--   - encoding: Pr_{y←Z_N^m}[y ∈ BAD] → |{y : y ∈ BAD}| / |Z_N^m|; reason: the uniform probability of a finite event
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Claim 4.4, p. 10

import Mathlib
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3

namespace DCPFourierNoGo

/-- **Claim 4.4** (arXiv:2609.40062v1, p. 10). Let `n ≥ 1`, `N = 2^n`, split the `m = L·s`
samples into `L` blocks of `s` coordinates, let the summaries have `r` bits and the digests
keep the `n − ℓ` most significant bits of each label (Definition 4.2), with `ℓ ≤ n`,
`2^r ≤ n` and `2^s ≤ n^c` (the paper's `r = log n`, `s = c log n`, `ℓ = ⌊2n/3⌋`). Then for
`y` uniform on `Z_N^m`,
`Pr[y ∈ BAD] ≤ m n^{c+1} 2^{ℓ−n}`. -/
theorem claim_4_4 (n L s r ℓ : ℕ) (c : ℝ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) :
    badProb r ℓ n L s ≤ ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n := by sorry

end DCPFourierNoGo
