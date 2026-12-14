-- Prove2me | Theorems.hex_5b.hex_12.Thm_Alimi2026BMG_theorem_6
-- name    : Alimi2026BMG.theorem_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:22.942775+00:00
-- url     : https://prove2.me/theorems/5b12cef7-d35c-5556-b85b-9997df989bfe
-- title:
--   Theorem 6: price of stability unbounded for location-type-uniform costs
-- statement:
--   With one baker paying epsilon and one miller paying 1 + epsilon at every regular location (0 < epsilon < 1/2), the all-home profile is the only pure Nash equilibrium (welfare 0), while both agents meeting at a regular location gives welfare 1 - 2 epsilon > 0.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Theorem 6

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem theorem_6 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G)
    (hB : (univ.filter (fun a => G.isBaker a = true)).card = 1)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hpB : ∀ a l, G.isBaker a = true → l ≠ G.home → G.p a l = ε)
    (hpM : ∀ a l, G.isBaker a = false → l ≠ G.home → G.p a l = 1 + ε) :
    (∀ s : A → L, IsPNE G s ↔ s = fun _ => G.home) ∧
      (∀ l : L, l ≠ G.home → welfare G (fun _ => l) = 1 - 2 * ε) ∧ 0 < 1 - 2 * ε := by
  sorry

end Alimi2026BMG
