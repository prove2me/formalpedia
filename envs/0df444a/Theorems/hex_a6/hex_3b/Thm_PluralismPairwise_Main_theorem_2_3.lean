-- Prove2me | Theorems.hex_a6.hex_3b.Thm_PluralismPairwise_Main_theorem_2_3
-- name    : PluralismPairwise.Main.theorem_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:24.23186+00:00
-- url     : https://prove2.me/theorems/a63b8d38-a010-58d7-9871-d362d85263ed
-- title:
--   Theorem 2.3 — S-RUMs are exactly the separable zero-threshold case
-- statement:
--   Fix a finite task with a feasible output at each input, a link function, $\beta>0$, and a unanimous rule aggregator. Every nonnegative local score function has a one-priority, perfectly separable model whose zero-threshold response agrees on all four responses at every query and whose aggregate-utility maximizers over every rule subset equal the summed-score maximizers. Conversely, every normalized perfectly separable priority model has a nonnegative local score function with the same response and maximizer properties.
--
--   Differences from the source:
--   - encoding: the source defines priority models as normalized but footnote 8 exempts the forward construction → Lean keeps normalization separate and does not require it of the forward model; reason: this exactly expresses the footnote and preserves arbitrary score gaps at the same $\beta$
--   - reading: the reverse proof's displayed local scores may be negative although Definition 2.8 requires nonnegative scores → Lean requires the resulting score function to be nonnegative; reason: the proof permits a common shift, which preserves every difference and maximizer
--   - encoding: the source writes equality of response distributions → Lean states equality of functions on all four response constructors; reason: this makes the zero indifference and conflict probabilities explicit without changing an instance
-- source:
--   arXiv:2607.02672v2, Theorem 2.3, p. 13 (PDF 14)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Theorem 2.3, p. 13 (PDF 14), including both response
directions, all four coordinates, and both learning-target clauses. -/
theorem theorem_2_3 {X : Type*} [Fintype X] [DecidableEq X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (h : LinkFunction) (beta : ℝ) (hbeta : 0 < beta)
    (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (hunanimous : Unanimous phi) :
    (∀ V : (x : X) → Y x → ℝ, NonnegativeScore V →
      ∃ MV : PriorityModel (Fin 1) (Rule X Y), IsPriorityModel MV ∧
        PerfectlySeparableModel MV ∧
        (∀ q, zeroResponse h beta phi MV q = srumResponse h beta V q) ∧
        (∀ S : Set (Rule X Y),
          argMaxOn S (fun F => ∑ x, V x (F x)) = argMaxOn S (aggregateUtility MV))) ∧
    (∀ (I : Type) (_ : Fintype I) (M : PriorityModel I (Rule X Y)),
      IsPriorityModel M → IsNormalized M → PerfectlySeparableModel M →
      ∃ VM : (x : X) → Y x → ℝ, NonnegativeScore VM ∧
        (∀ q, zeroResponse h beta phi M q = srumResponse h beta VM q) ∧
        (∀ S : Set (Rule X Y),
          argMaxOn S (fun F => ∑ x, VM x (F x)) = argMaxOn S (aggregateUtility M))) := by sorry

end PluralismPairwise.Main
