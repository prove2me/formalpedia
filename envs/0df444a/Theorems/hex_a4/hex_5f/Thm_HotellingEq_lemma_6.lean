-- Prove2me | Theorems.hex_a4.hex_5f.Thm_HotellingEq_lemma_6
-- name    : HotellingEq.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:33.406514+00:00
-- url     : https://prove2.me/theorems/a45f9921-300b-5b92-ba42-3f32445a38cc
-- title:
--   Lemma 6 — after a utility-preserving right shift no deviation to the right helps
-- statement:
--   For m > 2 and a Section 3 equilibrium S, if moving candidate i to x ∈ (s_i, s_{i+1}) keeps every candidate's utility, then in the new profile S′ no candidate gains by moving to any y ∈ (x, R] \ S′.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "a strategy y ∈ (x, 1]" → y ∈ (x, R]; reason: typo: the candidate space of Section 3 is [0, R] (the proof of Lemma 2 writes (s′_{i+1}, 1] for the right end of the line too)
--   - reading: "u(s, S) = u(s′, S′)" → every candidate keeps her utility: u(s′_j, S′) = u(s_j, S) for all j; reason: the hypothesis as used in the proof of Lemma 2 via Lemma 1
--   - encoding: m > 2 → 2 < S.card; reason: m is the number of candidates
-- source:
--   arXiv:2412.12523v2, Lemma 6, p. 24

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 6 (PDF p. 24): for `m > 2`, if moving candidate `i` from `s_i` to `x ∈ (s_i, s_{i+1})` keeps every utility, then in `S′` no candidate gains by moving to any `y ∈ (x, R]`. -/
theorem lemma_6 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc) (hm : 2 < S.card)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (x : ℝ) (hx : x ∈ I.Pc) (hsx : s < x)
    (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hU : ∀ t ∈ S, utilSet I.μ (moveTo S s x) (if t = s then x else t) = utilSet I.μ S t) :
    ∀ t ∈ moveTo S s x, ∀ y ∈ Set.Ioc x (I.R : ℝ), y ∉ moveTo S s x →
      utilSet I.μ (insert y ((moveTo S s x).erase t)) y ≤ utilSet I.μ (moveTo S s x) t := by sorry

end HotellingEq
