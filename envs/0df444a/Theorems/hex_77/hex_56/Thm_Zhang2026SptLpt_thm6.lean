-- Prove2me | Theorems.hex_77.hex_56.Thm_Zhang2026SptLpt_thm6
-- name    : Zhang2026SptLpt.thm6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:37.266318+00:00
-- url     : https://prove2.me/theorems/775639b8-f331-5750-b758-c6c26a805a04
-- title:
--   Theorem 6: PoA_F = S/S_H when S > (2h-1) s_m
-- statement:
--   For nondecreasing positive speeds, 1 <= h < m and S > (2h-1) s_m, the total-completion-time PoA equals S/S_H.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, Theorem 6

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem thm6 (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (hcond : (2 * (h : ℝ) - 1) * s ⟨m - 1, by omega⟩ < ∑ i, s i) :
    PoAFEq s h ((∑ i, s i) / ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) := by
  sorry

end Zhang2026SptLpt
