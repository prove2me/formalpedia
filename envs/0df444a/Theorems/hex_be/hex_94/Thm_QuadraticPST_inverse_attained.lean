-- Prove2me | Theorems.hex_be.hex_94.Thm_QuadraticPST_inverse_attained
-- name    : QuadraticPST.inverse_attained
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:38:23.647471+00:00
-- url     : https://prove2.me/theorems/be94cbba-7919-5400-a5ba-5a83fec3a82e
-- title:
--   Existence of smallest realizations
-- statement:
--   For integers $d\ge2$ and $t>0$, choose either the pseudo-equitable or the ordinary equitable requirement. A finite simple graph realizes $tJ_d$ with singleton endpoints and has order exactly
--   $$
--   P_t(d)\quad\text{or}\quad E_t(d),
--   $$
--   respectively. Thus the infima used in the comparison refer to nonempty families and are attained.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 2, §1.1, attainment for the two minima. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L95-L101

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {d t : ℕ}

theorem QuadraticPST.inverse_attained (b : Bool) (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (x y : W), Fintype.card W = least b t d ∧ Realizes H x y d t b := by sorry
