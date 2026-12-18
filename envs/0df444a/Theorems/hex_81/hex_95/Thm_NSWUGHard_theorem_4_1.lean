-- Prove2me | Theorems.hex_81.hex_95.Thm_NSWUGHard_theorem_4_1
-- name    : NSWUGHard.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:29.656793+00:00
-- url     : https://prove2.me/theorems/819528f0-90fe-590a-a027-ab29d63ae373
-- title:
--   Theorem 4.1 (Meta Theorem) — UG-hardness of the Family 2 promise problem with gap (3/n)(1 − ε) vs 65/81 + 3ε
-- statement:
--   For every rational $\varepsilon\in(0,1)$, assuming the Unique Games Conjecture (Conjecture 2.1), it is NP-hard to distinguish, given an instance of Problem Instance Family 2 (with its group partition and large goods), between
--
--   - **YES:** there is an allocation $X$ in which $2n/3$ agents are allocated a large good they value at $1/\varepsilon$ and all agents not allocated such a good receive utility at least $(3/n)(1-\varepsilon)$;
--   - **NO:** for every allocation $X$ in which $2n/3$ agents receive a large good they value at $1/\varepsilon$, the set $N'$ of agents who do not receive one satisfies $\sum_{u\in N'}v_u(X_u)\le65/81+3\varepsilon$.
--
--   Differences from the source:
--   - reading: "assuming the unique games conjecture" → hypothesis UGC = Conjecture 2.1 as printed on p. 8 (bi-regular graphs, YES with (1 − δ)|A| fully satisfied left nodes, NO with < δ fraction satisfiable); reason: this is the version of the conjecture the paper states and uses
--   - encoding: "a set of n agents"; the YES bound (3/n)(1 − ε) → IsFamily2 requires n ≥ 1; reason: nondegeneracy: 3/n is undefined at n = 0, and the empty instance would lie in both the YES and NO sets
--   - encoding: an instance from Problem Instance Family 2 → the partition into groups and the designation of the large goods are part of the encoded input; reason: they are needed to state the family's conditions (values alone do not identify the large goods when ε ≥ (√5 − 1)/2)
--   - reading: "2n/3 agents are allocated a large good they value at 1/ε"; N′ = agents who do not receive a large good → the number of agents receiving at least one large good valued 1/ε equals 2n/3; N′ = the other agents; reason: there are exactly 2n/3 large goods, so each such agent receives exactly one and no large good is left, hence "not receiving a large good" and "not receiving one valued 1/ε" coincide
--   - encoding: NP-hardness, instances with rational values → PromiseNPHard: Karp reductions from every NP language (published CookPvsNP one-tape machines) into binary encodings of instances with nonnegative rational data; reason: standard formalization of "NP-hard to distinguish"; same instances
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem 4.1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_aa.hex_09.Def_NSWUGHard_Family2
import Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem 4.1 (Meta Theorem)** (arXiv:2605.27098v2, p. 13). For every rational `ε ∈ (0, 1)`,
assuming the Unique Games Conjecture, it is NP-hard to distinguish, for instances of Problem
Instance Family 2 (with their groups and large goods), between
* YES: some allocation gives `2n/3` agents a large good they value at `1/ε` and every other agent
  utility at least `(3/n)(1 − ε)`;
* NO: for every allocation in which `2n/3` agents receive a large good they value at `1/ε`, the
  agents `N'` who receive none have `Σ_{u∈N'} v_u(X_u) ≤ 65/81 + 3ε`. -/
theorem theorem_4_1 (hUGC : UGC) (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    PromiseNPHard (fam2Yes ε) (fam2No ε) := by sorry

end NSWUGHard
