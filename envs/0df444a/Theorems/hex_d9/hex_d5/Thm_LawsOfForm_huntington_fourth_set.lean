-- Prove2me | Theorems.hex_d9.hex_d5.Thm_LawsOfForm_huntington_fourth_set
-- name    : LawsOfForm.huntington_fourth_set
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:45:55.993844+00:00
-- url     : https://prove2.me/theorems/d9d510fc-6355-56dc-9079-cec558a36a5a
-- title:
--   Huntington 1933 — the fourth set gives a Boolean algebra
-- statement:
--   Let a sum and a negation on any class be commutative, associative and idempotent in the sum, with Huntington's fourth postulate: the negation of (a' + b') added to the negation of (a' + b) is a. Then negation is undone by itself, a + a' is the same for every a, its negation is a zero for the sum, and both distributive laws hold, with the product defined as the negation of the sum of negations.
-- source:
--   E. V. Huntington, New sets of independent postulates for the algebra of logic, Trans. AMS 35 (1933) 274–304, the fourth set, postulates 4.3–4.6 and theorems 4.10, 4.11, 4.15, 4.34, 4.35; cited in the note to Chapter 6.

set_option autoImplicit false

namespace LawsOfForm
theorem huntington_fourth_set {α : Type} (add : α → α → α) (neg : α → α)
    (h3 : ∀ a b : α, add a b = add b a) (h4 : ∀ a b c : α, add (add a b) c = add a (add b c))
    (h5 : ∀ a : α, add a a = a)
    (h6 : ∀ a b : α, add (neg (add (neg a) (neg b))) (neg (add (neg a) b)) = a) :
    (∀ a : α, neg (neg a) = a) ∧
    (∀ a b : α, add a (neg a) = add b (neg b)) ∧
    (∀ a b : α, add (neg (add b (neg b))) a = a) ∧
    (∀ a b c : α, neg (add (neg a) (neg (add b c))) =
      add (neg (add (neg a) (neg b))) (neg (add (neg a) (neg c)))) ∧
    (∀ a b c : α, add a (neg (add (neg b) (neg c))) = neg (add (neg (add a b)) (neg (add a c)))) := by sorry
end LawsOfForm
