-- Prove2me | Theorems.hex_92.hex_8d.Thm_LubyRackoff_three_round_not_strong
-- name    : LubyRackoff.three_round_not_strong
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:49:49.206249+00:00
-- url     : https://prove2.me/theorems/928d2b1c-d98f-5cbd-bdea-7f3141057bcf
-- title:
--   Three Feistel rounds are not a strong PRP
-- statement:
--   If $|G|=N\ge 2$, some distinguisher making at most $3$ queries (to the permutation or its inverse) satisfies
--   $$\mathrm{Adv}^{\mathrm{sprp}}_{\Psi_3}(D)\ge 1-\frac2N.$$
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

namespace LubyRackoff

/-- Three rounds are not a strong PRP: some distinguisher making 3 forward or inverse
queries has advantage at least `1 - 2/N` against the 3-round Feistel network. -/
theorem three_round_not_strong {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] :
    ∃ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded 3 ∧
      1 - 2 / (Fintype.card G : ℝ) ≤ sprpAdv 3 D := by
  sorry

end LubyRackoff
