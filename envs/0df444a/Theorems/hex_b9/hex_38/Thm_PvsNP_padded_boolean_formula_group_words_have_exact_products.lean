-- Prove2me | Theorems.hex_b9.hex_38.Thm_PvsNP_padded_boolean_formula_group_words_have_exact_products
-- name    : PvsNP.padded_boolean_formula_group_words_have_exact_products
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:34.919994+00:00
-- url     : https://prove2.me/theorems/b938cc87-f5e9-5847-8e90-ecc259ad1abb
-- title:
--   Padded Boolean formula group words have exact products
-- statement:
--   Suppose every allowed group target is a commutator of two allowed targets. A balanced Boolean formula of depth h gives two words of length 5^h. Their products detect the true and false polarities respectively, returning the specified target for the matching polarity and the identity otherwise.
-- source:
--   Barrington's commutator construction, with five equal slots for a fixed-radix address. https://doi.org/10.1016/0022-0000(89)90037-8

import Definitions.hex_71.hex_98.Def_PvsNP_PaddedGroupFormulaInterface

theorem PvsNP.padded_boolean_formula_group_words_have_exact_products {G : Type} [Group G] (split : G → G × G) (allowed : G → Prop)
    (split_spec : ∀ g, allowed g →
      allowed (split g).1 ∧ allowed (split g).2 ∧
        PvsNP.PaddedGroupFormula.commutator (split g).1 (split g).2 = g)
    {depth : ℕ} (tree : PvsNP.PaddedGroupFormula.Tree depth) (goal : G)
    (membership : allowed goal) :
    ((PvsNP.PaddedGroupFormula.compile split tree goal).1.length = 5 ^ depth ∧
      (PvsNP.PaddedGroupFormula.compile split tree goal).2.length = 5 ^ depth) ∧
    ((PvsNP.PaddedGroupFormula.compile split tree goal).1.prod =
      (if PvsNP.PaddedGroupFormula.truth tree then goal else 1) ∧
      (PvsNP.PaddedGroupFormula.compile split tree goal).2.prod =
      (if PvsNP.PaddedGroupFormula.truth tree then 1 else goal)) := by sorry
