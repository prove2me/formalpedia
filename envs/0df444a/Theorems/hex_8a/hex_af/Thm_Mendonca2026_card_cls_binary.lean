-- Prove2me | Theorems.hex_8a.hex_af.Thm_Mendonca2026_card_cls_binary
-- name    : Mendonca2026.card_cls_binary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:13:48.957412+00:00
-- url     : https://prove2.me/theorems/8aafb080-e98e-5c95-9caf-2d2edfdb0a81
-- title:
--   For q = 2 the class counts satisfy t(N+1) = t(N)(t(N)+1): 1, 2, 6, 42, 1806
-- statement:
--   For binary trees, the number of classes at depth N + 1 is t(t + 1) where t is the number at depth N, and the counts at depths 0 to 4 are 1, 2, 6, 42, 1806.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Section 2, totals of Table 1

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem card_cls_binary (N : ℕ) :
    Fintype.card (Cls 2 (N + 1)) = Fintype.card (Cls 2 N) * (Fintype.card (Cls 2 N) + 1) ∧
      (Fintype.card (Cls 2 0) = 1 ∧ Fintype.card (Cls 2 1) = 2 ∧ Fintype.card (Cls 2 2) = 6 ∧
        Fintype.card (Cls 2 3) = 42 ∧ Fintype.card (Cls 2 4) = 1806) := by
  sorry

end Mendonca2026
