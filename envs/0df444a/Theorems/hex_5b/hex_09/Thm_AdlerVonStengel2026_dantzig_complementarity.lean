-- Prove2me | Theorems.hex_5b.hex_09.Thm_AdlerVonStengel2026_dantzig_complementarity
-- name    : AdlerVonStengel2026.dantzig_complementarity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-03T15:42:55.164879+00:00
-- url     : https://prove2.me/theorems/5b094f50-d6c6-5718-90e5-7a3c04bea866
-- title:
--   Section 5: complementarity in Dantzig's game
-- statement:
--   For every column equilibrium strategy $(p,t)$ of Dantzig's game $K$: $t\cdot(-d^\top p)=0$; if $t>0$ then $p/t$ solves the Dantzig system; if $-d^\top p>0$ then $t=0$ and $p$ is a Farkas certificate.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 5, display before the assumption on M

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem dantzig_complementarity {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha : IsColEq (Kmat A b c) a) :
    a none * (-(dvec b c ⬝ᵥ (a ∘ some))) = 0 ∧
    (0 < a none → DantzigSol A b c (fun i => a (some i) / a none)) ∧
    (0 < -(dvec b c ⬝ᵥ (a ∘ some)) → a none = 0 ∧ IsFarkas A b c (a ∘ some)) := by sorry

end AdlerVonStengel2026
