-- Prove2me | Theorems.hex_65.hex_75.Thm_MixedEFM_theorem_4_1
-- name    : MixedEFM.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:27.872264+00:00
-- url     : https://prove2.me/theorems/6575b71d-9629-52d7-93ae-967388d4c5b6
-- title:
--   Theorem 4.1 — EFM always exists for indivisible items and cake
-- statement:
--   For every nonempty finite agent set, every finite item set (including no items), arbitrary real additive item values, and every cake with non-negative measurable integrable densities, there is a complete mixed allocation whose measurable cake pieces partition $[0,1]$ and which is EFM exactly as in Definition 2.3.
--
--   Differences from the source:
--   - generalization: existence under the standing 0/1 cake normalization → existence for every valid non-negative integrable cake density; reason: positive per-agent scaling preserves EFM and zero-valued agents are already normalized, so the statement specializes to the normalized one.
--   - encoding: agents N={1,...,n} and items M=[m] → arbitrary finite types with agents nonempty; reason: equivalent finite indexing, including m=0.
--   - encoding: a non-negative density f_i on [0,1] with u_i(X) = ∫_X f_i a real number → density measurable, IntegrableOn [0,1] and non-negative on [0,1]; reason: the paper's cake utilities are finite reals, and Lean's integral would silently be 0 for a non-integrable density.
-- source:
--   arXiv:2511.04891v2, Theorem 4.1, p. 12

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

/-- Theorem 4.1 (arXiv:2511.04891v2, p.12), stated without the paper's WLOG normalization.
It covers one or more agents, no indivisible items, arbitrary real item values, and every valid
non-negative integrable cake density. -/
theorem theorem_4_1 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by sorry

end MixedEFM
