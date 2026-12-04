-- Prove2me | Theorems.hex_56.hex_90.Thm_AdlerVonStengel2026_brooks_reny
-- name    : AdlerVonStengel2026.brooks_reny
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:39:15.199898+00:00
-- url     : https://prove2.me/theorems/56901a93-2016-5741-a4c9-d8759af21767
-- title:
--   Theorem 2: the Brooks-Reny game
-- statement:
--   Let $M>0$ and let $(\bar z,w^*)$ be an optimum of $P_M$ with $\mathbf1^\top\bar z<M$. Then $E_M$ has value $w^*$ and $w^*\ge0$; $w^*=0$ iff the Dantzig system is feasible, and in that case $Mh$ solves it for every column equilibrium strategy $(h,\sigma)$ of $E_M$; $w^*>0$ iff the Dantzig system is infeasible, and in that case every row equilibrium strategy $(u,\lambda)$ has $\lambda=0$, $u$ is a Farkas certificate with $d^\top u=-w^*$, and $(u,0,0)$ is an optimum of $D_M$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 3, Theorem 2

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem brooks_reny {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) :
    IsValue (Emat A b c M) ws ∧ 0 ≤ ws ∧
    (ws = 0 ↔ ∃ z, DantzigSol A b c z) ∧
    (ws = 0 → ∀ h, IsColEq (Emat A b c M) h → DantzigSol A b c (fun i => M * h (some i))) ∧
    (0 < ws ↔ ¬ ∃ z, DantzigSol A b c z) ∧
    (0 < ws → ∀ q, IsRowEq (Emat A b c M) q →
      q none = 0 ∧ IsFarkas A b c (q ∘ some) ∧ dvec b c ⬝ᵥ (q ∘ some) = -ws ∧
        IsDMOpt A b c M (q ∘ some) 0 0) := by sorry

end AdlerVonStengel2026
