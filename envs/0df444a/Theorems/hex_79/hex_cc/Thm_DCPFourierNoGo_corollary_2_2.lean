-- Prove2me | Theorems.hex_79.hex_cc.Thm_DCPFourierNoGo_corollary_2_2
-- name    : DCPFourierNoGo.corollary_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:51.18215+00:00
-- url     : https://prove2.me/theorems/79cc1035-f2a7-5dfb-b860-d8d0f79e1394
-- title:
--   Corollary 2.2 — one run of Simon's algorithm has advantage at most $\mathrm{poly}(n)2^{-n/3}$
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. One run of the algorithm of [Sim26] uses $m=L\cdot s$ samples, split into $L$ blocks of $s=c\log n$ coordinates with $r=\log n$-bit Step-3 summaries; here $2^r\le n$ and $2^s\le n^c$. After Step 3 it works only with the Step-3 state, the labels $y$ being discarded, and it outputs one of $\{\mathrm{restart},0,1\}$. Such a run distinguishes the case where the least-significant bit of $d$ is $0$ from the case where it is $1$ with advantage (Definition 3.1) at most $\mathrm{poly}(n)\,2^{-n/3}$. Explicitly, for every continuation of the run after Step 3,
--
--   $$
--   \mathrm{adv}\big(\rho^{(3)}_{d_0},\rho^{(3)}_{d_1}\big)\le 4\,m\,n^{c+1}\,2^{-n/3},
--   $$
--
--   which is $4k\,n^{2c+2}\,2^{-n/3}$ for $m=k\,n^{c+1}$.
--
--   So a single run of Simon's algorithm carries only exponentially small information about the secret.
--
--   Differences from the source:
--   - generalization: one run of the algorithm of [Sim26] (Steps 4-7, not specified in the paper) with output in {restart, 0, 1} → every finite-outcome POVM on the Step-3 system (z, b, h, summaries) with labels discarded; reason: the paper uses only that Steps 4-7 act on the Step-3 state without y (p. 4); Simon's Steps 4-7 and its ignoring z are one such POVM
--   - reading: poly(n) · 2^{−n/3} → 4 · m · n^{c+1} · 2^{−n/3}; reason: the proof bounds the advantage by m√(K/N) + 2·m n^{c+1} 2^{ℓ−n} with K = 2^{n−ℓ}, ℓ = ⌊2n/3⌋ (pp. 10-11); this is at most 4 m n^{c+1} 2^{−n/3}, a polynomial for m = k n^{c+1}
--   - reading: "the cases where the least-significant bit of d is 0 vs. 1" → any two secrets d₀, d₁ ∈ Z_N with d₀ even and d₁ odd; reason: the states depend on d only through d mod 2
--   - generalization: L = m/(c log n) blocks of s = c log n coordinates and r = log n summary bits (tacitly integers) → arbitrary naturals L, s, r with m = L·s, 2^r ≤ n and 2^s ≤ n^c (c real); reason: when log n and c log n are integers, r = log n and s = c log n satisfy the hypotheses with equality, so the paper's case is covered
--   - generalization: m = k n^{c+1} samples → any m = L·s, with the bound stated in terms of m; reason: m = k n^{c+1} is one instance
--   - reading: Simon's Step-3 state after discarding y and z → the Step-3 state with y discarded and z kept as a classical register; reason: a POVM may ignore z, so every algorithm that discards z is covered (Remark 2.5)
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Corollary 2.2, p. 5 (proof in Section 4.2, pp. 9-11)

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3

namespace DCPFourierNoGo

open ShadowTomography.QuantumLB

/-- **Corollary 2.2** (arXiv:2609.40062v1, p. 5). Let `n ≥ 1`, `N = 2^n`, and split the
`m = L·s` samples into `L` blocks of `s` coordinates with `r`-bit summaries, `2^r ≤ n` and
`2^s ≤ n^c` (Simon's `r = log n`, `s = c log n`). Let `d₀, d₁ ∈ Z_N` have least-significant
bit `0` and `1`. One run of Simon's algorithm acts, after Step 3, only on the Step-3 state
`ρ^{(3)}_d`; for every continuation (Steps 4-7, or any other quantum algorithm with a finite
output set such as `{restart, 0, 1}`), modelled as a POVM `P` on the Step-3 system, the
distinguishing advantage between `d₀` and `d₁` is at most
`4 m n^{c+1} 2^{−n/3}` — a polynomial in `n` times `2^{−n/3}` when `m = k n^{c+1}`. -/
theorem corollary_2_2 (n L s r : ℕ) (c : ℝ) (hn : 1 ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (P : POVM U (Step3Space r L s n)) :
    advantage P (rho3 r d₀) (rho3 r d₁) ≤
      4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 3) := by sorry

end DCPFourierNoGo
