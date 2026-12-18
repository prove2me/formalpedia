-- Prove2me | Theorems.hex_a0.hex_70.Thm_PropRankAgg_theorem_5_5
-- name    : PropRankAgg.theorem_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:17.183603+00:00
-- url     : https://prove2.me/theorems/a07032c1-2f90-5007-89c8-3b759c9ee493
-- title:
--   Theorem 5.5 — the Flow-adjusting Borda rule is pair-priceable (any maximum flow)
-- statement:
--   For every profile $R$ on any number $m$ of candidates and every run of the Flow-adjusting Borda rule on $R$ — any tie-breaking and any maximum flow in each round's network $G_{x_i}$ — the output ranking is pair-priceable for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: FB(R) is one ranking chosen with a fixed tie-breaking order → every ranking FB can output on R under some tie-breaking and with any maximum flow in each round (the paper: the theorem holds regardless of the maximum flow chosen) (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - encoding: a flow is f : E → ℝ≥0 on the edges of G_{x*}; candidate vertices only for y ∈ X_i \ {x*} → f : V → V → ℝ vanishing off E; FBVertex m has a candidate vertex for every y ∈ C, those outside X_i \ {x*} isolated; reason: functions vanishing off E are functions on E; isolated vertices carry no flow and change no flow value
--   - encoding: π : ℛ × A(▷) → [0, 1] → π : Ranking m → Fin m × Fin m → ℝ, with the range [0, 1] and conditions (1)–(4) imposed only on pairs in A(▷) = pairSet o; reason: values off A(▷) enter no condition, so the restriction of π to ℛ × A(▷) is exactly the paper's payment function
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Theorem 5.5, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_a5.hex_d0.Def_PropRankAgg_PairPriceable
import Definitions.hex_1c.hex_84.Def_PropRankAgg_FB

open ManipPotential

namespace PropRankAgg

/-- **Theorem 5.5** (arXiv:2508.16177v2, p. 16, PDF 17). The Flow-adjusting Borda rule is
pair-priceable: for every profile `R` on any number `m` of candidates and every run of FB on `R`
with output `▷` — any tie-breaking and *any* maximum flow in each round's network `G_{x_i}` (the
paper: "the following statement holds regardless of the exact maximum flow chosen") — `▷` is
pair-priceable for `R`. -/
theorem theorem_5_5 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBRun R o flows) :
    PairPriceable R o := by sorry

end PropRankAgg
