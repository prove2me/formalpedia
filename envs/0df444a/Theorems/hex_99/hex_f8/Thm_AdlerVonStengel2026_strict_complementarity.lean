-- Prove2me | Theorems.hex_99.hex_f8.Thm_AdlerVonStengel2026_strict_complementarity
-- name    : AdlerVonStengel2026.strict_complementarity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:37:45.27648+00:00
-- url     : https://prove2.me/theorems/99f88fe6-9abd-55b1-92a9-533595a0c8b3
-- title:
--   Remark 2: complete strict complementarity
-- statement:
--   There is $M_0>0$ such that for every $M\ge M_0$, the game $\widehat G_M=\begin{pmatrix}K\\K-I+\eta\mathbf1\mathbf1^\top\end{pmatrix}$ ($\eta=1/(M+1)$) has value $0$, and every column equilibrium $a=(p,t)$ satisfies $Ka\le0$ and $a-Ka\ge\eta\mathbf1$, and for each coordinate exactly one of $a_i$, $-(Ka)_i$ is positive. If $(P)$ and $(D)$ are both feasible, then $t>0$, $(y,x)=p/t$ is an optimal pair, and $y_i+(b-Ax)_i>0$, $x_j+(A^\top y-c)_j>0$ for all $i,j$. If the Dantzig system is infeasible, then $t=0$, $p$ is a Farkas certificate, and every coordinate in the support of any Farkas certificate is in the support of $p$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 5, Remark 2

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem strict_complementarity {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      IsValue (Ghat A b c M) 0 ∧
      ∀ a, IsColEq (Ghat A b c M) a →
        Kmat A b c *ᵥ a ≤ 0 ∧ (fun _ => 1 / (M + 1)) ≤ a - Kmat A b c *ᵥ a ∧
        (∀ o, (0 < a o ∧ (Kmat A b c *ᵥ a) o = 0) ∨ (a o = 0 ∧ (Kmat A b c *ᵥ a) o < 0)) ∧
        ((∃ x, PFeas A b x) → (∃ y, DFeas A c y) →
          0 < a none ∧
          IsOptD A b c (fun i => a (some (Sum.inl i)) / a none) ∧
          IsOptP A b c (fun j => a (some (Sum.inr j)) / a none) ∧
          (∀ i, 0 < a (some (Sum.inl i)) / a none +
            (b - A *ᵥ (fun j => a (some (Sum.inr j)) / a none)) i) ∧
          (∀ j, 0 < a (some (Sum.inr j)) / a none +
            (Aᵀ *ᵥ (fun i => a (some (Sum.inl i)) / a none) - c) j)) ∧
        ((¬ ∃ z, DantzigSol A b c z) →
          a none = 0 ∧ IsFarkas A b c (a ∘ some) ∧
          ∀ q, IsFarkas A b c q → ∀ i, 0 < q i → 0 < a (some i)) := by sorry

end AdlerVonStengel2026
