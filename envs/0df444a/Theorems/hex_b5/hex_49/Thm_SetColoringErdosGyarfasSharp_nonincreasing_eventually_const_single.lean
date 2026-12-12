-- Prove2me | Theorems.hex_b5.hex_49.Thm_SetColoringErdosGyarfasSharp_nonincreasing_eventually_const_single
-- name    : SetColoringErdosGyarfasSharp.nonincreasing_eventually_const_single
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:33:38.138767+00:00
-- url     : https://prove2.me/theorems/b549cc46-abf6-5279-b330-f7a4c655aab4
-- title:
--   Nonincreasing eventually const single (ARR-2026-7XGSB2R0M69XZARR)
-- statement:
--   Formalized theorem `SetColoringErdosGyarfasSharp.nonincreasing_eventually_const_single` from **Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^(4) Families** (`ARR-2026-7XGSB2R0M69XZARR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L2504-L2541

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.nonincreasing_eventually_const_single (v : Nat) :
    ∀ (h : Nat → Nat), h 0 ≤ v → (∀ k, h (k + 1) ≤ h k) → ∃ K, ∀ k, K ≤ k → h k = h K := by sorry
