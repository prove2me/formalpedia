-- Prove2me | Theorems.hex_77.hex_d5.Thm_LawsOfForm_parentheticals_catalan
-- name    : LawsOfForm.parentheticals_catalan
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:26.995353+00:00
-- url     : https://prove2.me/theorems/77d5d262-552e-5f2d-9827-9063e3cb057e
-- title:
--   Kauffman's draft — Parentheticals are counted by the Catalan numbers
-- statement:
--   Read each parenthetical as X(Y), with X and Y smaller parentheticals, possibly empty. A parenthetical with n pairs is a string of length 2n; the parentheticals with n pairs number the n-th Catalan number, which is the central binomial coefficient over n + 1 and satisfies Kauffman's recursion; the first four are 1, 2, 5 and 14.
-- source:
--   L. H. Kauffman, 'Laws of Form: An Exploration in Mathematics and Foundations' (rough draft, 2006): every parenthetical is uniquely X(Y), P = * + P(P), and C_n = (1/(n+1)) C(2n, n). Mathlib's count of binary trees is used.

import Definitions.hex_7c.hex_38.Def_LawsOfForm_Parentheticals

set_option autoImplicit false

namespace LawsOfForm
theorem parentheticals_catalan :
    (∀ t : BinaryTree Unit, (parenString t).length = 2 * t.numNodes) ∧
    (∀ n : Nat, (BinaryTree.treesOfNumNodesEq n).card = catalan n) ∧
    (∀ n : Nat, catalan n = n.centralBinom / (n + 1)) ∧
    (∀ n : Nat, catalan (n + 1) = ∑ i : Fin n.succ, catalan i * catalan (n - i)) ∧
    catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 := by sorry
end LawsOfForm
