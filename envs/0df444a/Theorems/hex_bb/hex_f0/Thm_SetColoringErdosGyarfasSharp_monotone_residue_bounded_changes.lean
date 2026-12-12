-- Prove2me | Theorems.hex_bb.hex_f0.Thm_SetColoringErdosGyarfasSharp_monotone_residue_bounded_changes
-- name    : SetColoringErdosGyarfasSharp.monotone_residue_bounded_changes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:34:27.745513+00:00
-- url     : https://prove2.me/theorems/bbf04be4-7dd4-530e-9090-0f9f5bad941b
-- title:
--   Monotone residue bounded changes: Theorem 28 (Constructive Quantitative Bound on Strict Changes Along Residue Classes mod d,
-- statement:
--   Theorem 28 (Constructive Quantitative Bound on Strict Changes Along Residue Classes mod d,
--       ZERO Classical.choice):
--       For ALL d >= 1 and ANY prefix length N:
--         (1) Any bounded-above non-decreasing sequence a(s) <= a(s + d) <= M has at most d * M
--             strict increases across all s < N.
--         (2) Any non-increasing Nat sequence g(s + d) <= g(s) has at most sum_{r < d} g(r)
--             strict drops across all s < N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SetColoringErdosGyarfasSharp.monotone_residue_bounded_changes` from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L2436-L2502

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.monotone_residue_bounded_changes (d N M : Nat) (hd : 1 ≤ d) (a g : Nat → Nat)
    (ha_mono : ∀ s, a s ≤ a (s + d)) (ha_bd : ∀ s, a s ≤ M)
    (hg_mono : ∀ s, g (s + d) ≤ g s) :
    strictRiseCount d a N ≤ d * M ∧ strictDropCount d g N ≤ sumNat d g := by sorry
