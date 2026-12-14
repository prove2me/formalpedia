-- Prove2me | Theorems.hex_c5.hex_c5.Thm_Alimi2026BMG_corollary_3_2
-- name    : Alimi2026BMG.corollary_3_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:29.141259+00:00
-- url     : https://prove2.me/theorems/c5c5ab3b-5d4d-5039-b0c5-5ef684480ebd
-- title:
--   Corollary 3 (2): balanced LAU games have a socially optimal equilibrium
-- statement:
--   For LAU cost q with 0 < q < 1, a regular location, and equally many bakers and millers, some pure Nash equilibrium has welfare at least that of every profile.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Corollary 3, part (2)

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem corollary_3_2 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = true)).card =
      (univ.filter (fun a => G.isBaker a = false)).card) :
    ∃ s : A → L, IsPNE G s ∧ ∀ t : A → L, welfare G t ≤ welfare G s := by
  sorry

end Alimi2026BMG
