-- Prove2me | Theorems.hex_a6.hex_b8.Thm_GeneralQPA_theorem_S4_19
-- name    : GeneralQPA.theorem_S4_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:12.084586+00:00
-- url     : https://prove2.me/theorems/a6b82911-62b7-5e1d-ae4a-495404225ed7
-- title:
--   Theorem S4.19 — extensive all-site utility of overhang removal, uniform in $m$ (Eq. (12))
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $R=m/n$ and $I^*=\min\{i\mid D_{k,i+1}>R\}$ with $D_{k,d+1}=\infty$. The worst-case all-site utility of the overhang-removal protocol satisfies
--
--   $$ {}^k\mathcal F_{\mathrm{all}}=\prod_{i=k+1}^{I^*}\frac{D_{k,i}^2}{p_kR}\prod_{i\notin\{k,\dots,I^*\}}\frac{D_{k,i}^2}{D_{k,i}^2+p_iR}+o^{(n)}_{d,p}(1),$$
--
--   uniformly in $m\ge1$. For $R>0$ full purification is impossible; the utility has cusps where the removal reaches a new overhang.
--
--   Differences from the source:
--   - reading: kF_all → the worst-case utility over the orbit (Eq. (S13a)); reason: U|k⟩⟨k|U† is ψ_k for nondegenerate p_k
--   - reading: o^{(n)}_{d,p}(1) 'uniform in m' → ∀ η > 0 ∃ N ∀ n ≥ N ∀ m ≥ 1: |error| ≤ η; reason: Section S1 A and the statement after Eq. (12)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.19, p. 31 (PDF 47)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.19 (Extensive overhang all-site utility), PDF 47 (main text Eq. (12)). With
`R = m/n` and `I* = min{i | D_{k,i+1} > R}` (`D_{k,d+1} = ∞`), the overhang-removal protocol has
`kF_all = Π_{i=k+1}^{I*} D_{k,i}²/(p_k R) · Π_{i ∉ {k,…,I*}} D_{k,i}²/(D_{k,i}² + p_i R) + o^{(n)}_{d,p}(1)`
(Eq. (S185)), uniformly in `m`. -/
theorem theorem_S4_19 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m →
      |worstAllSite k n m p (overhangProtocol d k n m) -
          (∏ i ∈ Finset.univ.filter (fun i => k < i ∧ i ≤ realTerminal p k ((m : ℝ) / n)),
              specGap p k i ^ 2 / (p k * ((m : ℝ) / n))) *
            ∏ i ∈ Finset.univ.filter (fun i => ¬ (k ≤ i ∧ i ≤ realTerminal p k ((m : ℝ) / n))),
              specGap p k i ^ 2 / (specGap p k i ^ 2 + p i * ((m : ℝ) / n))| ≤ η := by sorry

end GeneralQPA
