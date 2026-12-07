-- Prove2me | Theorems.hex_50.hex_67.Thm_GeneralQPA_theorem_S6_3
-- name    : GeneralQPA.theorem_S6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:40.694483+00:00
-- url     : https://prove2.me/theorems/50674d40-cf2f-588c-b9b9-67c728474e08
-- title:
--   Theorem S6.3 — overhang removal is asymptotically minimax optimal
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum. Let ${}^k\mathcal F^*_{\mathrm{all}}$ be the optimal worst-case all-site utility over all channels $H^{\otimes n}\to H^{\otimes m}$ and ${}^k\mathcal F^*_{\mathrm{one}}$ the optimal worst-case one-site utility over channels into the totally symmetric subspace $W_{[m]}$. Then, for fixed $m$,
--
--   $$ {}^k\mathcal F^*_{\mathrm{all}}={}^k\mathcal F_{\mathrm{all}}+o_{d,p,m}(n^{-1}),$$
--
--   and, uniformly over all $m\in\mathbb N$,
--
--   $$ {}^k\mathcal F^*_{\mathrm{one}}={}^k\mathcal F_{\mathrm{one}}+o_{d,p}(n^{-1}),$$
--
--   where ${}^k\mathcal F_{\mathrm{all}},{}^k\mathcal F_{\mathrm{one}}$ are the utilities of the overhang-removal protocol (Theorems S4.12 and S4.31).
--
--   Differences from the source:
--   - reading: optimal utilities kF*_all, kF*_one (minimax = Bayesian, Section S2 A) → sup over channels (one-site: channels with outputs in W_[m]) of the worst-case utility; reason: the minimax definition (S13); the paper states both coincide
--   - reading: 'uniformly over all m ∈ ℕ' → ∀ η > 0 ∃ N ∀ n ≥ N ∀ m ≥ 1; reason: m ≥ 1 outputs
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S6.3, p. 71 (PDF 87)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S6.3 (Asymptotic optimality), PDF 87. The overhang-removal protocol is asymptotically
minimax optimal: for fixed `m`, `kF*_all = kF_all + o_{d,p,m}(n^{−1})` (Eq. (S536)); for the one-site
loss, `kF*_one = kF_one + o_{d,p}(n^{−1})` uniformly over all `m ∈ ℕ` (Eq. (S537)). Here `kF*` are the
optimal worst-case utilities over all channels (one-site: channels into `W_{[m]}`). -/
theorem theorem_S6_3 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) :
    (∀ m : ℕ, 1 ≤ m → ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      |optimalAllSite k n m p - worstAllSite k n m p (overhangProtocol d k n m)| ≤ η / n) ∧
    (∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m →
      |optimalOneSite k n m p - worstOneSite k n m p (overhangProtocol d k n m)| ≤ η / n) := by sorry

end GeneralQPA
