-- Prove2me | Theorems.hex_c9.hex_82.Thm_AdlerVonStengel2026_face_proper_example
-- name    : AdlerVonStengel2026.face_proper_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:38:08.15964+00:00
-- url     : https://prove2.me/theorems/c982fa57-baad-53ed-a878-be2a3a010e6a
-- title:
--   Section 6: the example A = 0, b = -1, c = 0
-- statement:
--   For $A=(0)$, $b=-1$, $c=0$ and any $M\ge1$: $(0,1)$ is an optimum of $P_M$ and the assumption on $M$ for $G_M$ holds; the column equilibria of $G_M$ are the $(p_1,p_2,t)$ with $t=0$, $p_2\ge0$, $p_1+p_2=1$, $p_1\ge1/(M+1)$; the optima $(u,0,0)$ of $D_M$ are exactly $u=(1,0)$; and the row equilibria of $E_M$ are exactly $(1,0,0)$. So the face of $G_M$ equilibria that corresponds to the row equilibria is a proper face.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 6, closing example

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem face_proper_example (M : ℝ) (hM : 1 ≤ M) :
    IsPMOpt (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M 0 1 ∧
    GoodBound (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M ∧
    (∀ a, IsColEq (Gmat (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M) a ↔
      a none = 0 ∧ 0 ≤ a (some (Sum.inr 0)) ∧
      a (some (Sum.inl 0)) + a (some (Sum.inr 0)) = 1 ∧ 1 / (M + 1) ≤ a (some (Sum.inl 0))) ∧
    (∀ u, IsDMOpt (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M u 0 0 ↔
      u (Sum.inl 0) = 1 ∧ u (Sum.inr 0) = 0) ∧
    (∀ q, IsRowEq (Emat (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M) q ↔
      q none = 0 ∧ q (some (Sum.inl 0)) = 1 ∧ q (some (Sum.inr 0)) = 0) := by sorry

end AdlerVonStengel2026
