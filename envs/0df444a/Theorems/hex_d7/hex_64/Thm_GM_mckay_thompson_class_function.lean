-- Prove2me | Theorems.hex_d7.hex_64.Thm_GM_mckay_thompson_class_function
-- name    : GM.mckay_thompson_class_function
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T21:52:28.388013+00:00
-- url     : https://prove2.me/theorems/d764c9c2-a260-4207-ac5c-1f62ecd3628a
-- title:
--   A McKay–Thompson assignment is a class function
-- statement:
--   A McKay-Thompson assignment is a class function: for all elements g and k of the group, the graded series of the conjugate k * g * k^(-1) equals the graded series of g, pointwise in the grading - 'the graded traces of nontrivial elements g of M on such a representation may be interesting as well'.  Graded traces are constant on conjugacy classes, which is why McKay-Thompson series Tg are indexed by conjugacy classes of the monster.
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file) ('the graded traces of nontrivial elements g of M on such a representation may be interesting as well', 'Norton computed the lower-order terms of such graded traces, now known as McKay–Thompson series Tg')

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

/-!
A McKay–Thompson assignment is a class function: the graded trace series is invariant
under conjugation, "the graded traces of nontrivial elements g of M on such a
representation may be interesting as well" — T(k·g·k⁻¹) = T(g) pointwise in the grading,
which is exactly the "invariant under simultaneous conjugation" requirement at the
level of a single series.
-/

namespace GM

theorem mckay_thompson_class_function (G : Type) [Group G] (A : GM.McKayThompsonAssignment G)
    (g k : G) : A.T (k * g * k⁻¹) = A.T g := by sorry

end GM
