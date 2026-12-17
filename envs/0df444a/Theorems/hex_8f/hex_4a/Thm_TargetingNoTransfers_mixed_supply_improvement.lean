-- Prove2me | Theorems.hex_8f.hex_4a.Thm_TargetingNoTransfers_mixed_supply_improvement
-- name    : TargetingNoTransfers.mixed_supply_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:05:06.004614+00:00
-- url     : https://prove2.me/theorems/8f4a239a-7776-5c69-a36c-c73458df6ee4
-- title:
--   A welfare improvement for a partially served group
-- statement:
--   Suppose a feasible supply split gives a group a positive amount of one good and zero of another. Under the group standing assumptions there exists a feasible split $u$ with
--   $$\sum_l W_l(u_l)>\sum_l W_l(s_l).$$
--
--   The boundary marginal-value argument excludes such partial service at a welfare maximum.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix E.1, pp. 61–63, Lemma 11 and the exchange following it (unused supply can be assigned directly)

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.mixed_supply_improvement {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N)
    (hn : ∀ r i, 0 ≤ sr r i) (hf : ∀ i, ∑ r, sr r i ≤ GP.s i)
    (r : Fin R) (j k : Fin N) (hj : sr r j = 0) (hk : 0 < sr r k) :
    ∃ u : Fin R → Pt N, (∀ l i, 0 ≤ u l i) ∧ (∀ i, ∑ l, u l i ≤ GP.s i) ∧
      ∑ l, groupValue GP l (sr l) < ∑ l, groupValue GP l (u l) := by sorry
