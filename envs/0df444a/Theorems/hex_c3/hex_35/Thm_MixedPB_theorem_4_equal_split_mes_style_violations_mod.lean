-- Prove2me | Theorems.hex_c3.hex_35.Thm_MixedPB_theorem_4_equal_split_mes_style_violations_mod
-- name    : MixedPB.theorem_4_equal_split_mes_style_violations_mod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:40.773151+00:00
-- url     : https://prove2.me/theorems/c3353807-537a-52ca-a6b6-24737a5af9f6
-- title:
--   Theorem 4 — Equal-Split and MES-Style can violate EJRk (module form)
-- statement:
--   For each method in $\{Equal\text{-}Split,MES\text{-}Style\}$ and every $k\in\mathbb N$, some mixed rule containing that MES method violates $\alpha$-budget EJRk. For $k=1$ with either method, and for every $k$ with MES-Style, this already occurs with large-project tie-breaking Greedy first and MES second.
--
--   Differences from the source:
--   - encoding: “does not necessarily” → explicit existential instances, profiles, runs, and violating outcomes; reason: preserves the source quantifiers.
--   - encoding: large-project tie-breaking → dedicated Greedy and MES run relations selecting maximum-cost projects among tied choices; reason: states the second sentence operationally.
--
--
--   **Formalization Note** This is the statement of [Theorem 4](p2m:theorem/90b63ef2-85e0-523c-9b99-a33c8e9fb40f), unchanged except that `AdverseMethod` and `UsesAdversePayment` are imported from the platform definition `Def_MixedPB_AdverseMethod` instead of being declared inline. The verbatim copy exists because the server's target checker rejects every proof of a target whose formal statement declares inline definitions (prove2me_feedback issue #3).
-- source:
--   arXiv:2606.23320v2, Theorem 4, PDF p. 12

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_5d.hex_ee.Def_MixedPB_AdverseMethod

set_option autoImplicit false

namespace MixedPB

/-- Theorem 4, PDF p. 12.  Both the unrestricted existence and the stronger
Greedy-first/MES-second clause are stated, for every `k : ℕ` including zero.  Every
witness is a valid mixed-rule input: `0 < B_G ≤ B_MES ≤ B` and `c(P₀) ≤ B_MES`. -/
theorem theorem_4_equal_split_mes_style_violations_mod (k : ℕ) :
    (∀ M : AdverseMethod,
      ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_MES α : ℝ)
        (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
        AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
        UsesAdversePayment M I B_MES P₀ π ∧
        IsPreallocationProfile I P₀ α π b ∧
        IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I α k Pstar) ∧
    (k = 1 → ∀ M : AdverseMethod,
      ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
        (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
        0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
        AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
        UsesAdversePayment M I B_MES P₀ π ∧
        IsPreallocationProfile I P₀ α π b ∧
        IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k Pstar) ∧
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsMESStylePayment I B_MES P₀ π ∧
      IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k Pstar) := by sorry

end MixedPB
