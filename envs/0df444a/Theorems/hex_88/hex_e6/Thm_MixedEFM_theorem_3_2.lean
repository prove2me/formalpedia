-- Prove2me | Theorems.hex_88.hex_e6.Thm_MixedEFM_theorem_3_2
-- name    : MixedEFM.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:28:04.876952+00:00
-- url     : https://prove2.me/theorems/88e6dbb9-58a0-58b2-aae9-7b2f65f20903
-- title:
--   Theorem 3.2 — cake-to-money reduction preserving the discrete allocation
-- statement:
--   Under the normalization $u_i(C)\in\{0,1\}$, every fixed complete indivisible allocation $A$ that is both EF1 and envy-freeable can be extended, without permuting its bundles, by a measurable cake partition to an EFM mixed allocation.
--
--   Differences from the source:
--   - generalization: existence of an EF1 and envy-freeable allocation implies an EFM allocation exists → every fixed EF1 and envy-freeable A has an A-preserving EFM extension; reason: the proof on pp. 10-12 states and proves this stronger form; it implies the printed implication.
--   - encoding: a non-negative density f_i on [0,1] with u_i(X) = ∫_X f_i a real number → density measurable, IntegrableOn [0,1] and non-negative on [0,1]; reason: the paper's cake utilities are finite reals, and Lean's integral would silently be 0 for a non-integrable density.
-- source:
--   arXiv:2511.04891v2, Theorem 3.2, p. 10

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

/-- Theorem 3.2 (arXiv:2511.04891v2, p.10), in the A-preserving form proved in the paper.
The cake normalization is retained because envy-freeability is not invariant under per-agent
rescaling. -/
theorem theorem_3_2 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (A : Allocation Agent Item)
    (hC : C.Valid) (hnorm : C.Normalized)
    (hEF1 : Fairness.EF1 I A) (hfree : Fairness.EnvyFreeable I A) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧ Fairness.EFM I C X := by sorry

end MixedEFM
