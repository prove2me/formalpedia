-- Prove2me | Theorems.hex_9e.hex_3f.Thm_Davidiuk2026Chores_lemma_4_4_pass
-- name    : Davidiuk2026Chores.lemma_4_4_pass
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:21.877637+00:00
-- url     : https://prove2.me/theorems/9e3febba-667c-5002-8e5e-be4c09bd8c52
-- title:
--   Lemma 4.4: otherwise the next segment start is proper
-- statement:
--   If the endpoint W(t, floor(mB/t)) is proper, r t ≥ 1 and the pivot's A count is below r t, then W(t + 1, 0) is proper.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.4, outcome 2

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_4_pass (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hat : (avec r mA mB t (mB / (t.val + 1)) t : ℝ) < r t) (t' : Fin n)
    (ht' : t'.val = t.val + 1) :
    WProper r mA mB t' 0 := by
  sorry

end Davidiuk2026Chores
