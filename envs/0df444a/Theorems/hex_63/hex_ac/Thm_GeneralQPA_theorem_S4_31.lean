-- Prove2me | Theorems.hex_63.hex_ac.Thm_GeneralQPA_theorem_S4_31
-- name    : GeneralQPA.theorem_S4_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:14.931725+00:00
-- url     : https://prove2.me/theorems/63acee7e-2450-5348-b84c-96bef2393d8f
-- title:
--   Theorem S4.31 — overall one-site risk of overhang removal, uniform in $m$ (Eq. (13))
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $R=m/n$ and $I^*=\min\{i\mid D_{k,i+1}>R\}$. The one-site risk ${}^kL_{\mathrm{one}}=1-{}^k\mathcal F_{\mathrm{one}}$ of the overhang-removal protocol satisfies
--
--   $$ {}^kL_{\mathrm{one}}=\frac1n\Big(\sum_{i\ne k}\frac{p_i}{D_{k,i}^2}+\sum_{i=k+1}^{I^*}\big(D_{k,i}^{-1}-R^{-1}\big)\Big)+o_{d,p}(n^{-1}),$$
--
--   uniformly in $m\ge1$. In contrast with the all-site utility, the one-site risk vanishes as $n\to\infty$ even for extensive $m$.
--
--   Differences from the source:
--   - reading: kF_one (one-site utility) of the protocol → the worst-case one-site utility over the orbit (Eq. (S13b)); reason: U|k⟩⟨k|U† is ψ_k for nondegenerate p_k
--   - reading: o_{d,p}(n^{−1}) uniform in m → ∀ η > 0 ∃ N ∀ n ≥ N ∀ m ≥ 1; reason: Section S1 A and the statement
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.31, p. 40 (PDF 56)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.31 (Overall one-site asymptotics), PDF 56 (main text Eq. (13)). With `R = m/n` and
`I* = min{i | D_{k,i+1} > R}`, the one-site risk of the overhang-removal protocol is
`kL_one = (1/n)(Σ_{i≠k} p_i/D_{k,i}² + Σ_{i=k+1}^{I*} (D_{k,i}^{−1} − R^{−1})) + o_{d,p}(n^{−1})`
(Eq. (S266)), uniformly in `m`. -/
theorem theorem_S4_31 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m →
      |(1 - worstOneSite k n m p (overhangProtocol d k n m)) -
          (1 / (n : ℝ)) *
            ((∑ i ∈ Finset.univ.erase k, p i / specGap p k i ^ 2) +
              ∑ i ∈ Finset.univ.filter (fun i => k < i ∧ i ≤ realTerminal p k ((m : ℝ) / n)),
                (1 / specGap p k i - 1 / ((m : ℝ) / n)))| ≤ η / n := by sorry

end GeneralQPA
