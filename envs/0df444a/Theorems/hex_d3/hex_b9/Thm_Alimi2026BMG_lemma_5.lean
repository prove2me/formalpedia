-- Prove2me | Theorems.hex_d3.hex_b9.Thm_Alimi2026BMG_lemma_5
-- name    : Alimi2026BMG.lemma_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:16.224411+00:00
-- url     : https://prove2.me/theorems/d3b9ccce-87cb-5fb7-b351-ae2e1c499d6f
-- title:
--   Lemma 5: best equilibrium welfare for LAU costs 0 < q < 1
-- statement:
--   For LAU cost q with 0 < q < 1, a regular location, and at least as many bakers as millers, the largest welfare of a pure Nash equilibrium is (x* + nM)(1 - q) with x* = min(nB, floor(nM / q)): some equilibrium attains it and none exceeds it.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Lemma 5

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem lemma_5 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = false)).card ≤
      (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s =
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q)) ∧
    ∀ s : A → L, IsPNE G s → welfare G s ≤
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q) := by
  sorry

end Alimi2026BMG
