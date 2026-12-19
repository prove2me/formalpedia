-- Prove2me | Theorems.hex_b3.hex_49.Thm_MixedPB_seq_phragmen_step_from_equal_loads
-- name    : MixedPB.seq_phragmen_step_from_equal_loads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:05:30.566298+00:00
-- url     : https://prove2.me/theorems/b3499ad7-d432-5a39-a032-f2831ee1f8b7
-- title:
--   Seq-Phragmén step from equal loads buys the cheapest project per supporter
-- statement:
--   When all voters carry the same load $\ell_0$, a step of the adapted Sequential Phragmén rule (Appendix E) buys a fitting project of minimum cost per supporter, at time $\ell_0$ plus that cost per supporter.
--
--   Let every voter have load $\ell_0\in\mathbb R$, and let $S$ be the current selected set. Suppose Seq-Phragmén buys a project $p$ at time $t$. That is, its supporters have earned exactly $c(p)$ by time $t$,
--   $$
--   \sum_{i\in N_p}\max(0,\ t-\ell_0)=c(p),
--   $$
--   and no fitting project is fully earned at any earlier time. Then
--   $$
--   t=\ell_0+\frac{c(p)}{|N_p|}\qquad\text{and}\qquad \frac{c(p)}{|N_p|}\le\frac{c(q)}{|N_q|}
--   $$
--   for every project $q$ that fits into the remaining budget.
--
--   This generalizes the first step from zero loads ($\ell_0=0$). Uniformly shifting all loads changes nothing but the clock, so in particular any pre-allocation method that charges all voters equally does not change Seq-Phragmén's next choice.
--
--   **Formalization Note** The step is described by the hypotheses `ht` and `hmin` of the `step` constructor of `SeqPhragmenRun`, with constant loads `fun _ => ℓ₀`. Every project has a supporter by the `Instance` assumption.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (adapted Sequential Phragmén: initial loads from pre-allocation payments); generalizes MixedPB.seq_phragmen_first_step_from_zero_loads.

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_step_from_equal_loads {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (ℓ₀ : ℝ) (p : P) (t : ℝ)
    (ht : phragmenEarned I (fun _ => ℓ₀) p t = I.cost p)
    (hmin : ∀ q, AffordableAt I B S q → ∀ s < t,
      phragmenEarned I (fun _ => ℓ₀) q s < I.cost q) :
    t = ℓ₀ + I.cost p / (supporters I p).card ∧
    ∀ q, AffordableAt I B S q →
      I.cost p / (supporters I p).card ≤ I.cost q / (supporters I q).card := by sorry

end MixedPB
