-- Prove2me | Theorems.hex_c4.hex_17.Thm_Davidiuk2026Chores_lemma_7_1
-- name    : Davidiuk2026Chores.lemma_7_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:47.780661+00:00
-- url     : https://prove2.me/theorems/c4175080-a1e7-52a2-9fec-38dfb25cd8f4
-- title:
--   Lemma 7.1: the small-load certificate
-- statement:
--   For one good type and one chore type with normalized utilities a - λ i b, if λ 0 is the smallest ratio and λ i b i < 1 for every i ≠ 0, the complete allocation is PO.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 7.1

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_7_1 (n mA mB : ℕ) (lam : Fin (n + 1) → ℝ) (hl : ∀ i, 0 < lam i)
    (hmin : ∀ i, lam 0 ≤ lam i) (a b : Fin (n + 1) → ℕ) (hc : IsCompleteAlloc mA mB a b)
    (hs : ∀ i, i ≠ 0 → lam i * b i < 1) :
    IsPOMixed mA mB (fun _ => 1) lam a b := by
  sorry

end Davidiuk2026Chores
