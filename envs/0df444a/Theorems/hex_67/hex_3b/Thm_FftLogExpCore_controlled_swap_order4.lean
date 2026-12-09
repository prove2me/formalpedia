-- Prove2me | Theorems.hex_67.hex_3b.Thm_FftLogExpCore_controlled_swap_order4
-- name    : FftLogExpCore.controlled_swap_order4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:53:38.848335+00:00
-- url     : https://prove2.me/theorems/673ba8d6-0421-55fb-b2a4-031176375c79
-- title:
--   Controlled swap order4: Theorem 1 (Universal Controlled-Addition Swap Quarter-Turn & Order-4 Law):
-- statement:
--   Theorem 1 (Universal Controlled-Addition Swap Quarter-Turn & Order-4 Law):
--       For ALL x, y : Int, the three-shear sequence computes shearSwap (x, y) = (y, -x),
--       preserves squared Euclidean norm x^2 + y^2, and has exact order 4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FftLogExpCore.controlled_swap_order4` from `lean/FftLogExpCore.lean` (`ARR-2026-1BXNNHNTEA8DAB2R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Algebraic and Spectral-Repair Certificates for the 1/2 Logarithmic Exponent of Finite Fourier Transforms", AIRR.SCIENCE record ARR-2026-1BXNNHNTEA8DAB2R, https://airr.science/papers/ARR-2026-1BXNNHNTEA8DAB2R/ (DOI: 10.5281/zenodo.24648113) â€” lean/FftLogExpCore.lean#L19-L38

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem FftLogExpCore.controlled_swap_order4 (x y : Int) :
    shearSwap x y = (y, -x) ∧
    (let p := shearSwap x y; p.1 * p.1 + p.2 * p.2 = x * x + y * y) ∧
    (let p1 := shearSwap x y
     let p2 := shearSwap p1.1 p1.2
     let p3 := shearSwap p2.1 p2.2
     shearSwap p3.1 p3.2 = (x, y)) := by sorry
