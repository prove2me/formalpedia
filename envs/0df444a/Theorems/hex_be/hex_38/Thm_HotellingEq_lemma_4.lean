-- Prove2me | Theorems.hex_be.hex_38.Thm_HotellingEq_lemma_4
-- name    : HotellingEq.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:37.386177+00:00
-- url     : https://prove2.me/theorems/be3869a0-ee7f-586b-ae0a-ba2ef3e4a73e
-- title:
--   Lemma 4 — the ϵ-modified table characterizes partial ϵ-equilibria
-- statement:
--   For ϵ ≥ 0 and the table filled with conditions C1′, C2′, every cell as in Lemma 3 has T = 1 iff min-u ≥ max-d − ϵ and there are s_{i+2} < ⋯ < s_m in Pc with (a) u(s_j, S′) ≥ best-u(s_{j−1}, s_{j+1}) − ϵ for j ≥ i, (b) each such candidate gets at least min-u, (c) a new candidate at any p ∈ Pc \ S′, p ≥ s_{i−1}, gets at most max-d.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: max / best-u / best-r over (p, q) ∩ Pc → ∀-form bounds (BestUBound: every z ∈ (p, q) ∩ Pc gets at most v); reason: no value is assigned to an empty (p, q) ∩ Pc or an unattained maximum; equivalent wherever the maximum exists
--   - encoding: positions s_{i+2} < ⋯ < s_m ∈ Pc and S′ = {s_{i−1}, s_i, …, s_m} → a Finset T = {s_i, …, s_m} ⊆ Pc with card m − i + 1, min T = s_i and right neighbour s_{i+1}; S′ = T ∪ {s_{i−1}} (botSet); reason: same data; s_{i−1} = −∞ contributes no candidate
--   - reading: cells T(i, s_{i−1}, s_i, s_{i+1}, min-u, max-d) of the table → hypotheses: s_{i−1} = −∞ iff i = 1, s_{i+1} = +∞ iff i = m, positions in Pc, s_{i−1} < s_i < s_{i+1}, min-u, max-d ∈ V; reason: the cells the algorithm fills and reads (PDF 7, 18)
--   - reading: Algorithm 5 line 8: s_{i+2} ranges over Pc → for i = m − 1 the next position s_{i+2} is s_{m+1} = +∞; reason: Algorithm 4 sets T(m, ·) only for s_{m+1} = +∞; with s_{i+2} ∈ Pc every T(m − 1, ·) would stay 0
--   - encoding: best-u over an empty (p, q) ∩ Pc inside the algorithm → 0; reason: utilities are ≥ 0, so the inequalities of C1 against it hold as for an empty maximum
--   - reading: Appendix A.1: a cell with min-u < max-d is 0 → in the ϵ-table a cell with min-u < max-d − ϵ is 0 (C1′ checks min-u ≥ max-d − ϵ); reason: C1′ and Lemma 4 replace min-u ≥ max-d by min-u ≥ max-d − ϵ
-- source:
--   arXiv:2412.12523v2, Lemma 4, p. 20

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 4 (PDF p. 20): the analogue of Lemma 3 for the table filled with conditions C1′, C2′: `T = 1` iff `min-u ≥ max-d − ϵ` and there are `s_{i+2} < ⋯ < s_m` with (a) `u(s_j, S′) ≥ best-u(s_{j−1}, s_{j+1}) − ϵ`, (b), (c). -/
theorem lemma_4 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5Eps Pc R (massOracle V.μ) ε m i l s r mu md = true ↔
      (md - ε ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t + ε)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by sorry

end HotellingEq
