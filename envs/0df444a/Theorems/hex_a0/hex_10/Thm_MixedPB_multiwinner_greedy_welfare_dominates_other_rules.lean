-- Prove2me | Theorems.hex_a0.hex_10.Thm_MixedPB_multiwinner_greedy_welfare_dominates_other_rules
-- name    : MixedPB.multiwinner_greedy_welfare_dominates_other_rules
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:50:49.194268+00:00
-- url     : https://prove2.me/theorems/a0105c2c-6d77-5d1a-b04a-d42f046f089a
-- title:
--   In the multiwinner setting, Greedy has at least the welfare of Phragmén, BOS, Greedy-CC and value-greedy
-- statement:
--   Let $I$ be a **multiwinner** participatory-budgeting instance (Section 7.1 of the source: unit costs $c(p)=1$ and an integer total budget), let $B'\ge 0$ be a rule budget, and let $T$ be any outcome of Greedy (standard or with early stopping) with budget $B'$ started from the empty set. Write $\mathrm{sw}(S)=\sum_{i\in N}c(S\cap A_i)$ for utilitarian welfare. Then $T$ has at least the welfare of every outcome $T'$ produced, from the empty set and with the same budget $B'$, by any of the following rules:
--
--   1. adapted **sequential Phragmén**, with arbitrary initial loads;
--   2. **BOS** (Method of Equal Shares with Bounded Overspending), with arbitrary nonnegative initial voter budgets;
--   3. **Greedy Chamberlin–Courant**;
--   4. **value-greedy** for an arbitrary satisfaction function $\mu$.
--
--   That is, $\mathrm{sw}(T')\le\mathrm{sw}(T)$ in every case, for every tie-breaking. In the multiwinner setting the utilitarian ratio of Greedy (as defined in Section 2 of the source) is therefore $1$, and none of the proportional or coverage-oriented rules can beat it in welfare; this quantifies the welfare side of the welfare–proportionality trade-off that mixed rules interpolate.
--
--   **Formalization Note** The rules are the run relations `SeqPhragmenRun`, `BOSRun`, `GreedyCCRun`, `ValueGreedyRun` and `GreedyRun` of the platform definitions; the multiwinner assumption is `IsMultiwinnerInstance`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (utilitarian welfare, Greedy, utilitarian ratio), Section 7.1 (multiwinner setting), Section 7.2 (value-greedy) and Appendix E (Sequential Phragmén, BOS, Greedy-CC).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem multiwinner_greedy_welfare_dominates_other_rules {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant) (B : ℝ) (hB : 0 ≤ B)
    (T : Finset P) (hT : GreedyRun I B v ∅ T) :
    (∀ (ℓ ℓf : Fin n → ℝ) T', SeqPhragmenRun I B ℓ ∅ ℓf T' → welfare I T' ≤ welfare I T) ∧
    (∀ (b bf : Fin n → ℝ) T', (∀ i, 0 ≤ b i) → BOSRun I B b ∅ bf T' →
      welfare I T' ≤ welfare I T) ∧
    (∀ T', GreedyCCRun I B ∅ T' → welfare I T' ≤ welfare I T) ∧
    (∀ (μ : P → ℝ) T', ValueGreedyRun I μ B ∅ T' → welfare I T' ≤ welfare I T) := by sorry

end MixedPB
