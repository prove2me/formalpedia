-- Prove2me | Theorems.hex_bc.hex_b7.Thm_HILL_PRG_corollary_6_6
-- name    : HILL.PRG.corollary_6_6
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T22:25:15.556433+00:00
-- url     : https://prove2.me/theorems/bcb743d1-0697-5ad1-bc36-5a363c99686d
-- title:
--   Corollary 6.6 — the hashed hidden bits look uniform
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$ be a one-way function, let $k_n\ge125n^3$ be a P-time parameter as in (6.4), and let $h$, $h'$ be universal hash functions with the lengths of (6.2) and (6.7). Let $\mathcal D$ be the output law of the false-entropy construction (6.8),
--
--   $$
--   \mathcal D=\big\langle h'_U(\langle X'_1\odot Y'_1,\dots,X'_{k_n}\odot Y'_{k_n}\rangle),\ f'^{k_n}(X',I',R'),\ U,\ Y'\big\rangle,
--   $$
--
--   and let $\mathcal E$ be the same law with the $m_n$ hashed bits replaced by an independent uniform $Z\in_U\{0,1\}^{m_n}$. Here $f'(x,i,r)=\langle f(x),h_r(x)_{1..i+\lceil\log 2n\rceil},i,r\rangle$ as in (6.3), the indices $I'_j$ are uniform in $\{0,\dots,n-1\}$, and $m_n$ is given by (6.6). Then
--
--   $$
--   \mathcal D\ \approx_c\ \mathcal E,
--   $$
--
--   against uniform PPT distinguishers that also receive the advice $m_n$.
--
--   This is the computational half of Theorem 6.2; the paper derives it from Lemma 6.1 (the hidden bit on the set $\mathcal T$, via Goldreich–Levin) and Lemma 6.5 (the hybrid reduction).
--
--   **Formalization Note** The laws are the binary encodings `binaryLawD64` and `binaryLawE64` of the finite product seed used by the platform's formalization of Theorem 6.2.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, pp. 1386–1388, construction (6.1)–(6.8), Theorem 6.2 and Corollary 6.6; https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions

namespace HILL.PRG

/-- Corollary 6.6: for a one-way function, the output law 𝒟 of (6.8) and the law ℰ with
the hashed bits replaced by uniform bits are computationally indistinguishable. -/
theorem corollary_6_6 (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (h hp : HashFamily) (hh : h.IsUniversal) (hhp : hp.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n) :
    CompIndist (m64 F k) (fun n => outLen64 F h hp n (k n))
      (fun n => binaryLawD64 F h hp n (k n))
      (fun n => binaryLawE64 F h hp n (k n) (m64 F k n)) := by sorry

end HILL.PRG
