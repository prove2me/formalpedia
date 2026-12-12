-- Prove2me | Theorems.hex_b2.hex_cf.Thm_SetColoringErdosGyarfasSharp_sumFin_le_const
-- name    : SetColoringErdosGyarfasSharp.sumFin_le_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:34:12.467864+00:00
-- url     : https://prove2.me/theorems/b2cf03fd-523e-5fcc-b284-0329800d3efa
-- title:
--   Sum Fin le const (ARR-2026-7XGSB2R0M69XZARR)
-- statement:
--   Formalized theorem `SetColoringErdosGyarfasSharp.sumFin_le_const` from **Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^(4) Families** (`ARR-2026-7XGSB2R0M69XZARR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L1339-L1346

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.sumFin_le_const {n : Nat} (f : Fin n → Nat) (c : Nat)
    (h : ∀ i : Fin n, f i ≤ c) : sumFin f ≤ n * c := by sorry
