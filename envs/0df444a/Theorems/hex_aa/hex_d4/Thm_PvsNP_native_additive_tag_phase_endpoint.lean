-- Prove2me | Theorems.hex_aa.hex_d4.Thm_PvsNP_native_additive_tag_phase_endpoint
-- name    : PvsNP.native_additive_tag_phase_endpoint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:44.369626+00:00
-- url     : https://prove2.me/theorems/aad43b81-8ca8-5a9e-9e46-d1e4a0d156b2
-- title:
--   An additive tag patch recovers the exact native tape endpoint
-- statement:
--   Each native work-tape event updates its current symbol and then moves one cell or stays. When the symbol tag changes by a specified additive amount depending on the event, the final tag at each absolute address equals its initial tag plus one coefficient of the signed Laurent patch. The final head is the initial head plus the total displacement.
-- source:
--   Native work-tape zipper and a Laurent-polynomial accumulation of additions at absolute cells.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Turing.MultiTapeTM.Universal

theorem PvsNP.native_additive_tag_phase_endpoint {R : Type} [CommSemiring R] (tag : Option ℕ → R)
    (write : R → Option ℕ → Option ℕ)
    (translation : ∀ value old, tag (write value old) = tag old + value)
    (tape : Tape) (events : List (SignType × R)) :
    let move := fun dir : SignType => match dir with | .zero => (0 : ℤ) | .pos => 1 | .neg => -1
    let readAt := fun (t : Tape) (address : ℤ) =>
      if t.head ≤ address then t.right[(address - t.head).toNat]?.getD none
      else t.left[(t.head - address - 1).toNat]?.getD none
    let result := events.foldl (fun t a => t.apply (some (write a.2 t.read), a.1)) tape
    let delta := (events.map (fun a => move a.1)).sum
    let patch := events.foldr (fun a p => LaurentPolynomial.C a.2 +
      LaurentPolynomial.T (move a.1) * p) 0
    result.head = tape.head + delta ∧
      ∀ address, tag (readAt result address) =
        tag (readAt tape address) + patch.coeff (address - tape.head) := by sorry
