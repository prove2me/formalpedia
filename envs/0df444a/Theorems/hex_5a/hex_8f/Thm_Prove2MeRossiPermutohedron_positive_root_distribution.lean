-- Prove2me | Theorems.hex_5a.hex_8f.Thm_Prove2MeRossiPermutohedron_positive_root_distribution
-- name    : Prove2MeRossiPermutohedron.positive_root_distribution
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:38:30.791798+00:00
-- url     : https://prove2.me/theorems/5a8fdebb-fdb8-50ff-975c-7d8221f60ec9
-- title:
--   All roots and the exact count in each interval
-- statement:
--   For n≥3 the degree is n. Each real root is positive. There are n distinct real roots in total, of which n−2 lie strictly between zero and one, one equals one, and one lies strictly above one. [Original source](https://arxiv.org/html/2611.25741v1#S6.SS5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/rossi-permutohedron-roots/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/rossi-permutohedron-roots/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/rossi-permutohedron-roots/FORMALIZATION.md)
-- source:
--   Giovanni Rossi, Beyond geometric lattices, Theorem 6.11 and Conjecture 6.16, https://arxiv.org/html/2611.25741v1#S6.SS5

import Definitions.hex_1f.hex_e9.Def_Prove2MeRossiPermutohedron

open Prove2MeRossiPermutohedron

open scoped BigOperators

theorem Prove2MeRossiPermutohedron.positive_root_distribution (n : ℕ) (_hn : 3 ≤ n) :
    (characteristic n).natDegree=n ∧
    (∀ t : ℝ, (characteristic n).IsRoot t → 0 < t) ∧
    {t : ℝ | (characteristic n).IsRoot t}.ncard=n ∧
    {t : ℝ | (characteristic n).IsRoot t ∧ 0<t ∧ t<1}.ncard=n-2 ∧
    (characteristic n).IsRoot 1 ∧
    {t : ℝ | (characteristic n).IsRoot t ∧ 1<t}.ncard=1 := by sorry
