-- Prove2me | Theorems.hex_50.hex_5e.Thm_KidneyCore_theorem_8
-- name    : KidneyCore.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:20.561432+00:00
-- url     : https://prove2.me/theorems/505e3be6-450b-518f-8b86-8956409d5869
-- title:
--   Theorem 8 — deterministic type bounds for bounded cycles
-- statement:
--   For a (well-formed) $t$-type partition exchange economy with $n$ organizations and cycle bound $\Delta\ge2$, at most $(3t+1)(\Delta-1)n$ added donors suffice for a Pareto-optimal supplemented-core exchange. If every original vertex is utility-bearing, the same conclusion holds with the sharper bound $(2t+1)(\Delta-1)n$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Theorem 8

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal
import Definitions.hex_ec.hex_9a.Def_KidneyCore_HasTypeRepresentation

namespace KidneyCore

/-- Theorem 8, arXiv:2602.10725v2, p. 49: the full deterministic type bound, Pareto clause, and
the sharper no-existing-altruist bound. -/
theorem theorem_8 {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (t Δ : ℕ)
    (hΔ : 2 ≤ Δ) (hbound : E.graph.cycleBound = Δ)
    (htype : HasTypeRepresentation E.graph t) :
    HasParetoSupplementedCoreAtMost E
        ((3 * t + 1) * (Δ - 1) * Nat.card Org) ∧
      ((∀ v, E.utilityBearing v) →
        HasParetoSupplementedCoreAtMost E
          ((2 * t + 1) * (Δ - 1) * Nat.card Org)) := by sorry

end KidneyCore
