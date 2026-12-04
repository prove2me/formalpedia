-- Prove2me | Theorems.hex_ca.hex_eb.Thm_AdlerVonStengel2026_bijection_infeasible
-- name    : AdlerVonStengel2026.bijection_infeasible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:37:56.950519+00:00
-- url     : https://prove2.me/theorems/caeb12b0-402a-5294-996b-fd302115eef0
-- title:
--   Section 6 (ii): equilibrium sets when the Dantzig system is infeasible
-- statement:
--   Under the hypotheses of Section 6 with an infeasible Dantzig system: the column equilibria of $G_M$ are exactly the $(p,0)$ with $(p,0,0)$ feasible for $D_M$ and $-d^\top p\ge\eta$; $w^*\ge\eta$; $(u,0,0)$ is an optimum of $D_M$ iff $(u,0)$ is a column equilibrium of $G_M$ with $-d^\top u=w^*$; the row equilibria of $E_M$ are exactly the $(u,0)$ with $(u,0,0)$ optimal for $D_M$; and every optimum $(u,\lambda,\rho)$ of $D_M$ has $\lambda=\rho=0$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 6 (ii)

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem bijection_infeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (hB : GoodBound A b c M) (hinf : ¬ ∃ z, DantzigSol A b c z) :
    (∀ a, IsColEq (Gmat A b c M) a ↔
      a none = 0 ∧ DMFeas A b c (a ∘ some) 0 0 ∧ 1 / (M + 1) ≤ -(dvec b c ⬝ᵥ (a ∘ some))) ∧
    1 / (M + 1) ≤ ws ∧
    (∀ u, IsDMOpt A b c M u 0 0 ↔
      IsColEq (Gmat A b c M) (fun o => Option.elim o 0 u) ∧ -(dvec b c ⬝ᵥ u) = ws) ∧
    (∀ q, IsRowEq (Emat A b c M) q ↔ q none = 0 ∧ IsDMOpt A b c M (q ∘ some) 0 0) ∧
    (∀ u lam rho, IsDMOpt A b c M u lam rho → lam = 0 ∧ rho = 0) := by sorry

end AdlerVonStengel2026
