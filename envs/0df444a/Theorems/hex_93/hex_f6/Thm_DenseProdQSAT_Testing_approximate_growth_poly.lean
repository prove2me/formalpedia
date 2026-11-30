-- Prove2me | Theorems.hex_93.hex_f6.Thm_DenseProdQSAT_Testing_approximate_growth_poly
-- name    : DenseProdQSAT.Testing.approximate_growth_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:38.050682+00:00
-- url     : https://prove2.me/theorems/93f69d77-8c39-4fe7-8344-bfb2bb43b747
-- title:
--   Lemma 4.12 (variant) — polynomial growth of approximate bad-set ranges
-- statement:
--   This is a variant of Lemma 4.12 of the source (growth of the intermediate approximate ranges) with a polynomial dependence on $N$ of unspecified fixed degree.
--
--   Fix $k\ge2$ and $d\ge1$. There are constants $C\ge1$ and $E\ge1$, depending only on $k$ and $d$, with the following property. Let $0<\varepsilon\le1$, $J=\lceil\log_2(16/\varepsilon)\rceil$, $n,L\ge1$, let $\Phi$ be an instance on $n$ qudits, and fix for every ordered support $F$ an approximating collection of $L$ subsets of $V\setminus F$ of size at most $k-1$ (Definition 4.6). Put $N=Ld^{k-1}$. For every scale $i\in[J]$, every ordered support $F_t=(x_1,\dots,x_t)$ of distinct qudits with $t\le 4e^d/\tau_J$, and every $m\ge1$, the range family $\mathcal R_{i,F_t}=\{\widetilde R_i(A_t): A_t \text{ a local assignment on } F_t\}$ of approximate bad sets (Definition 4.7, Eq. (12)) has growth function
--
--   $$\pi_{\mathcal R_{i,F_t}}(m)\le\big(C\,N^{E}\,m\big)^{2dt}.$$
--
--   The source's Lemma 4.12 gives the exponent $E=d+1$ (with a factor $k$), using Lazard's degree bound in Lemma 4.9. Any fixed exponent suffices for the proof of Lemma 3.2, because only $\log N=O_{k,d}(\log(2/\varepsilon))$ enters the sample bound.
--
--   **Formalization Note.** The growth function is the actual maximum over $m$-tuples of points (repetitions allowed) of the number of trace patterns; the ranges are the sets `ApproxBadSet Φ Q F ψ i` over all local assignments `ψ` on `F`.
-- source:
--   Liu–Shao–Han–Zhang, STOC 2027 submission #35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/35.pdf , Lemma 4.12, Eq. (13), pp. 16-18 (variant with exponent E in place of d+1)

import Definitions.hex_5a.hex_94.Def_DenseProdQSAT_Testing_Approximation
set_option autoImplicit false

namespace DenseProdQSAT.Testing

theorem approximate_growth_poly (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, 1 ≤ E ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (n L : ℕ), 1 ≤ n → 1 ≤ L → ∀ (Φ : Instance n k d)
      (Q : CollectionFamily n k L) (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
      ∀ (F : List (Fin n)), F.Nodup →
        (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) →
      ∀ (m : ℕ), 1 ≤ m →
        (Growth (ApproxRanges Φ Q F i) m : ℝ) ≤
          (C * ((L * d ^ (k - 1) : ℕ) : ℝ) ^ E * m) ^ (2 * d * F.length) := by sorry

end DenseProdQSAT.Testing
