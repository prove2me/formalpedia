-- Prove2me | Theorems.hex_85.hex_76.Thm_Davidiuk2026Chores_lemma_4_2
-- name    : Davidiuk2026Chores.lemma_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:31.711516+00:00
-- url     : https://prove2.me/theorems/85761a20-50ee-5912-a663-c1ed5e836cea
-- title:
--   Lemma 4.2: the starting allocation is proper
-- statement:
--   Under H ≥ 1 and mA L ≤ mB H, the start S_{t0} of the allocation path (W(t0, 0), or W(1, mB) when L = 0) is proper.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.2

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_2 (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t0 : Fin n) (ht0 : t0.val = (univ.filter fun i => r i < 1).card)
    (h2 : mA * t0.val ≤ mB * (n - t0.val)) :
    WProper r mA mB t0 (if t0.val = 0 then mB else 0) := by
  sorry

end Davidiuk2026Chores
