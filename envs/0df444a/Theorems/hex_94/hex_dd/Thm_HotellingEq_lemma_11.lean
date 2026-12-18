-- Prove2me | Theorems.hex_94.hex_dd.Thm_HotellingEq_lemma_11
-- name    : HotellingEq.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:30.170917+00:00
-- url     : https://prove2.me/theorems/94dd9dca-9320-5beb-b104-6108c67e8d01
-- title:
--   Lemma 11 — the D.2.1 table satisfies Property 1 exactly
-- statement:
--   For the table of Appendix D.2.1 (finite Pc ⊆ ℤ₊, oracle for F, m ≥ 1), every cell (∆, η) with ∆ ≤ m, locations in Pc ∪ {±∞}, multiplicities at most m and min-u, max-d ∈ V has T = 1 iff Property 1 holds for it.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: cell η = (∆, s_{i−2}, …, s_{i+2}, λ_{i−2}, …, λ_{i+2}, min-u, max-d) → ∆ : ℕ and an MKey with the other twelve entries; reason: same data
--   - reading: Property 1: "there exist positions s_{i+3} < … < s_k ∈ Pc and multiplicities (λ_{i+3}, …, λ_k)" → the cell is valid (increasing locations, dummies with multiplicity 0 at the ends, total ≤ m, ∆ = 0 if s_{i+2} = +∞) and the further locations lie in Pc right of s_{i+2} with positive multiplicities summing to ∆; reason: ∆ counts the candidates after s_{i+2} (it drops by λ_{i+3} in (iii) and the start cell has ∆ = m − λ₁ − λ₂ − λ₃); the algorithm gives every other cell the value 0 (PDF 33)
--   - reading: the base case ∆ = 0 and cells the algorithm iterates over → hypotheses ∆ ≤ m, locations in Pc ∪ {±∞}, multiplicities ≤ m, min-u, max-d ∈ V; reason: the table is filled for these cells only (PDF 33)
-- source:
--   arXiv:2412.12523v2, Lemma 11, p. 34

import Definitions.hex_b7.hex_e6.Def_HotellingEq_multiTable

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 11 (PDF p. 34): for every cell `η` the algorithm of D.2.1 sets `T(η) = 1` iff Property 1 holds for `η`. -/
theorem lemma_11 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (d : ℕ)
    (hd : d ≤ m) (η : MKey) (h2 : ∀ a : ℝ, η.s2 = (a : WithBot ℝ) → a ∈ PcR Pc)
    (h1 : ∀ a : ℝ, η.s1 = (a : WithBot ℝ) → a ∈ PcR Pc) (h0 : η.s0 ∈ PcR Pc)
    (ht1 : ∀ a : ℝ, η.t1 = (a : WithTop ℝ) → a ∈ PcR Pc)
    (ht2 : ∀ a : ℝ, η.t2 = (a : WithTop ℝ) → a ∈ PcR Pc)
    (hl : η.l2 ≤ m ∧ η.l1 ≤ m ∧ η.l0 ≤ m ∧ η.r1 ≤ m ∧ η.r2 ≤ m)
    (hmu : η.mu ∈ VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m) (hmd : η.md ∈ VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m) :
    multiTable Pc R (massOracle V.μ) m d η = true ↔ Property1 V.μ (↑(PcR Pc) : Set ℝ) m d η := by sorry

end HotellingEq
