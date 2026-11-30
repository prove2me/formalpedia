-- Prove2me | Theorems.hex_aa.hex_f4.Thm_GM_norton_rule_conway_norton_reduction
-- name    : GM.norton_rule_conway_norton_reduction
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T22:13:34.019641+00:00
-- url     : https://prove2.me/theorems/aaf42048-81ef-513a-9c70-673c77efc486
-- title:
--   A Norton rule reduces to a McKay–Thompson assignment (goal)
-- statement:
--   The goal: a Norton rule reduces to a McKay-Thompson assignment - 'This is a generalization of the Conway-Norton conjecture, because Borcherds's theorem concerns the case where g is set to the identity.'  Given Norton's rule structure (graded dimensions Vdim of V(g) invariant under conjugation, q-expansion coefficients fcoef with the scalar-ambiguity conjugation law, and f(1, 1, tau) matching the J-coefficients), one extracts a conjugation-invariant graded series on the group: the McKay-Thompson assignment obtained from the graded dimensions of the rule.  This is the structural reduction of the generalized conjecture to the classical Conway-Norton (monstrous moonshine) level at g = the identity.
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file) ('This is a generalization of the Conway–Norton conjecture, because Borcherds’s theorem concerns the case where g is set to the identity.', 'a rule that assigns to each element g of the monster, a graded vector space V(g)')

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

/-!
The GOAL: a Norton rule reduces to a McKay–Thompson assignment at the identity level —
"This is a generalization of the Conway–Norton conjecture, because Borcherds's theorem
concerns the case where g is set to the identity."  From the graded-dimension bookkeeping
V(g) of a Norton rule (invariant under conjugation, with f(1, 1, τ) matching the
J-coefficients), one extracts a conjugation-invariant graded series on G: the
McKay–Thompson assignment obtained from the graded dimensions of the rule.
-/

namespace GM

theorem norton_rule_conway_norton_reduction (G : Type) [Group G] (r : GM.NortonRule G) :
    Nonempty (GM.McKayThompsonAssignment G) := by sorry

end GM
