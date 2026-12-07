-- Prove2me | Theorems.hex_74.hex_8d.Thm_CityGMW_vhide_hybrid
-- name    : CityGMW.vhide_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.35824+00:00
-- url     : https://prove2.me/theorems/748d8a50-5377-5eac-aa34-c9f6ebddeb25
-- title:
--   Hybrid lemma: vector commitment hiding from single-commitment hiding
-- statement:
--   For every vector-hiding adversary $H$ against commitments indexed by a nonempty finite vertex set $V$, $\mathrm{advVHide}(H) \le |V|\cdot\mathrm{advHide}(\mathrm{hybRed}(H))$, where `hybRed` is the fixed hybrid reduction that samples a uniform position $i$, commits to $m_1$ before position $i$ and to $m_0$ after it, and places its challenge commitment at position $i$.
-- source:
--   Standard hybrid argument; e.g. Goldreich, Foundations of Cryptography Vol. 1, Section 3.2.3 (hybrid technique)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

/-- **Hybrid lemma.** Hiding for a vector of `|V|` commitments reduces to hiding for one
commitment, losing a factor `|V|`, through the fixed hybrid reduction `hybRed`. -/
theorem vhide_hybrid {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (Cm : Commit)
    (H : VHider Cm V) :
    advVHide Cm H ≤ (Fintype.card V : ℝ) * advHide Cm (hybRed Cm H) := by
  sorry

end CityGMW
