-- Prove2me | Theorems.hex_b9.hex_74.Thm_OptBins_cuckoo_stash
-- name    : OptBins.cuckoo_stash
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:23.211389+00:00
-- url     : https://prove2.me/theorems/b9748b79-edcf-5440-a6c2-1436abcbfc97
-- title:
--   Cuckoo hashing with a stash: failure probability $4(s+1)!/(32n)^{s+1}$
-- statement:
--   Each of $n\ge1$ balls picks two independent uniform bins $u(i),v(i)$ among $m\ge16n$ bins. For every $s\ge0$, $$\Pr_{u,v}\big[\neg\,\mathrm{ValidCuckoo}(u,v,s)\big]\le\frac{4\,(s+1)!}{(32n)^{s+1}},$$ i.e. except with this probability there is a correct Cuckoo assignment (every ball in one of its two bins or in the stash, bins hold at most one ball) with at most $s$ balls in the stash. This is the probabilistic content of paper Theorem 4.10 / Theorem 4.14 with $c_{\mathrm{cuckoo}}=16$: failure $O(\delta)$ for $s\ge\log(1/\delta)/\log n$.
-- source:
--   G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Section 4.5, Theorem 4.10 and Theorem 4.14; Kirsch–Mitzenmacher–Wieder, More Robust Hashing: Cuckoo Hashing with a Stash, SIAM J. Comput. 2009, https://doi.org/10.1137/080728743

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBins

open OblivCircuit

/-- **Cuckoo hashing with a stash, explicit constants** (cf. Kirsch–Mitzenmacher–Wieder;
paper Theorem 4.10 / 4.14 needs success `1 - O(δ)` with stash `s ≥ log(1/δ)/log n`).
Each of `n ≥ 1` balls picks two independent uniform bins among `m ≥ 16 n`. The probability
that no correct Cuckoo assignment with stash at most `s` exists is at most
`4 · (s+1)! / (32 n)^(s+1)`.
(Proof route: deficiency form of Hall's theorem — failure gives `k ≥ 1` bins and
`k + s + 1` balls with both choices among them — then a union bound with
`C(m,k) ≤ (em/k)^k`, `C(n,j) ≤ (en/j)^j` and `∑ₖ kʳ 2⁻ᵏ ≤ r! 2^(r+1)`.) -/
theorem cuckoo_stash (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  sorry

end OptBins
