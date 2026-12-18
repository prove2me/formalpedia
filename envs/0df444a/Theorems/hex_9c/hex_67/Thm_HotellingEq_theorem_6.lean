-- Prove2me | Theorems.hex_9c.hex_67.Thm_HotellingEq_theorem_6
-- name    : HotellingEq.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:29.433752+00:00
-- url     : https://prove2.me/theorems/9c678f92-8be9-54f5-861b-4ed31dbcb5c4
-- title:
--   Theorem 6 (corrected: "no better than"; m ≥ 5) — voter locations do not suffice
-- statement:
--   For every m ≥ 5 there is a Section 3 instance with at least m voter locations and a pure Nash equilibrium such that every profile with all m candidates at voter locations is no better than a 1/(m+3)-equilibrium: for every ϵ < 1/(m + 3) it is not an ϵ-equilibrium (votes normalized to total mass 1, deviations to any point of [0, R]).
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - correction: "any strategy profile where candidates are restricted to voter locations is a 1/(m+3)-equilibrium", for every m → every such profile is no better than a 1/(m+3)-equilibrium (not an ϵ-equilibrium for any ϵ < 1/(m+3)), for every m ≥ 5; reason: evidence: PDF 14 "cannot yield a better approximation than 1/(m+3)", "no equilibrium better than a 1/(m+3)-approximation exists", and the proof (PDF 29) shows a gain of one vote of m + 3; m = 1 is false (one candidate at a voter location gets all votes: an exact equilibrium); m = 2 is false for every instance with at least two voter locations (a 2-candidate PNE {s1 < s2} has no voters in (s1, s2), and moving s1, s2 to the nearest voter locations a ≤ s1, b ≥ s2 gives an exact equilibrium at voter locations); for m = 3, 4 the Figure 5 construction does not apply and the claim is undetermined (HARD.md); we verified the construction exactly for m = 5, …, 9; excluded cases m ∈ {1, 2, 3, 4} (see DISPROOF.md, HARD.md)
--   - reading: "there exists an instance … such that any strategy profile where candidates are restricted to voter locations" → the instance has at least m voter locations (m ≤ |Pv|); reason: the proof's instance has m + 1 voter locations (PDF 29: "there are m+1 distinct voter locations"); with fewer than m voter locations no such profile exists and the claim would hold vacuously (one voter location and m candidates already has a PNE)
--   - encoding: votes rescaled to total mass 1 (footnote 7) → the normalized measure μNorm = μ / Σ_p F(p); reason: same utilities after rescaling
--   - reading: "strategy profile where candidates are restricted to voter locations" → profiles of m distinct points of Pv; deviations still range over [0, R] \ S; reason: the approximation is measured in the original instance (PDF 14, 29)
-- source:
--   arXiv:2412.12523v2, Theorem 6, p. 14

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 6 (PDF p. 14), corrected: for every `m ≥ 5` there is an instance with at least `m` voter locations (so that profiles at voter locations exist) and a pure Nash equilibrium such that every profile with all candidates at voter locations is no better than a `1/(m+3)`-equilibrium (votes normalized to total mass 1). -/
theorem theorem_6 (m : ℕ) (hm : 5 ≤ m) :
    ∃ I : IntInstance, m ≤ I.Pv.card ∧ (∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) ∧
      ∀ S : Finset ℝ, IsProfile I.PvR m S → ∀ ε : ℝ, ε < 1 / ((m : ℝ) + 3) →
        ¬ IsEpsEq I.μNorm I.Pc 0 ε S := by sorry

end HotellingEq
