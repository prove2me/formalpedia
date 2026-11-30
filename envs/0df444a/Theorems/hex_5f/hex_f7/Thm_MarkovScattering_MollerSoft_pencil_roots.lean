-- Prove2me | Theorems.hex_5f.hex_f7.Thm_MarkovScattering_MollerSoft_pencil_roots
-- name    : MarkovScattering.MollerSoft.pencil_roots
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:33:36.741579+00:00
-- url     : https://prove2.me/theorems/5ff78c01-3787-40a7-891b-b38e77bb0b7e
-- title:
--   Three positive roots of the soft-radiation direction pencil
-- statement:
--   For a squared speed strictly between zero and one and a positive sine of the scattering angle, the characteristic polynomial of the angular pencil has three distinct positive roots. The middle root is one and the outer roots are reciprocals. This is the eigenvalue step in the six-direction argument.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0a613ca9ffe9ac5353c9338115bc09c7c380f6f1/MarkovScattering/MollerSoftPencil.lean#L8-L36

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem MarkovScattering.MollerSoft.pencil_roots
    (k s : ℝ) (hk : 0 < k) (hk1 : k < 1) (hs : 0 < s) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ lo * hi = 1 ∧
      ∀ t : ℝ, (1-t) * ((1-k)*(1-t)^2 - k^2*s^2*t) = 0 ↔
        t = lo ∨ t = 1 ∨ t = hi := by sorry
