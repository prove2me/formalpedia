-- Prove2me | Theorems.hex_90.hex_b6.Thm_MixedPB_theorem_4_equal_split_mes_style_violations
-- name    : MixedPB.theorem_4_equal_split_mes_style_violations
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:47.260597+00:00
-- url     : https://prove2.me/theorems/90b63ef2-85e0-523c-9b99-a33c8e9fb40f
-- title:
--   Theorem 4 — Equal-Split and MES-Style can violate EJRk
-- statement:
--   For each method in $\{Equal\text{-}Split,MES\text{-}Style\}$ and every $k\in\mathbb N$, some mixed rule containing that MES method violates $\alpha$-budget EJRk. For $k=1$ with either method, and for every $k$ with MES-Style, this already occurs with large-project tie-breaking Greedy first and MES second.
--
--   Differences from the source:
--   - encoding: “does not necessarily” → explicit existential instances, profiles, runs, and violating outcomes; reason: preserves the source quantifiers.
--   - encoding: large-project tie-breaking → dedicated Greedy and MES run relations selecting maximum-cost projects among tied choices; reason: states the second sentence operationally.
-- source:
--   arXiv:2606.23320v2, Theorem 4, PDF p. 12

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB

inductive AdverseMethod
  | equalSplit
  | mesStyle
  deriving DecidableEq

def UsesAdversePayment {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (M : AdverseMethod) (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P)
    (π : Fin n → ℝ) : Prop :=
  match M with
  | .equalSplit => IsEqualSplitPayment I P₀ π
  | .mesStyle => IsMESStylePayment I B_MES P₀ π

/-- Theorem 4, PDF p. 12.  Both the unrestricted existence and the stronger
Greedy-first/MES-second clause are stated, for every `k : ℕ` including zero.  Every
witness is a valid mixed-rule input: `0 < B_G ≤ B_MES ≤ B` and `c(P₀) ≤ B_MES`. -/
theorem theorem_4_equal_split_mes_style_violations (k : ℕ) :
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
