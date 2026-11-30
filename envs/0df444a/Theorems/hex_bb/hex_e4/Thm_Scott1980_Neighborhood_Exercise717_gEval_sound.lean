-- Prove2me | Theorems.hex_bb.hex_e4.Thm_Scott1980_Neighborhood_Exercise717_gEval_sound
-- name    : Scott1980.Neighborhood.Exercise717.gEval_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:25:42.798607+00:00
-- url     : https://prove2.me/theorems/bbe44f0b-7517-5e35-b7ed-dcfe9377c0a1
-- title:
--   Exercise717: g Eval sound
-- statement:
--   **Soundness of the certificate.** If the memo certifies `⟨n, cert⟩` (ok-bit `1`), then `g` relates
--   `V_n` to `Q_{out}` (`out = cert.unpair.1`). Strong induction on the combined code `⟨n, cert⟩`; the node
--   case reads the two children from the memo table (`listGet_rtbl`) and applies the IH.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L482-L519
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L482-L519

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)

theorem Scott1980.Neighborhood.Exercise717.gEval_sound
    (P : ComputablePresentation D) (Q : ComputablePresentation E)
    (hEq : ∀ m, fe (Nat.pair m mIdx) = 1 ↔ Q.X m = E.master)
    (hU : ∀ a m, (∃ i, fU (Nat.pair i (Nat.pair a m)) = 1) ↔ u.rel (P.X a) (Q.X m))
    (hV : ∀ k1 k2 m, (∃ i, fV (Nat.pair i (Nat.pair (Nat.pair k1 k2) m)) = 1) ↔
        v.rel (prodNbhd (Q.X k1) (Q.X k2)) (Q.X m)) :
    ∀ n cert, (gEval fe fU fV mIdx (Nat.pair n cert)).unpair.1 = 1 →
      GRel u v (Vsharp D P n) (Q.X cert.unpair.1) := by sorry
