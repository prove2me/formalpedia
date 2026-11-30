-- Prove2me | Theorems.hex_b0.hex_70.Thm_fderiv_swap
-- name    : fderiv_swap
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:46:33.239141+00:00
-- url     : https://prove2.me/theorems/b070b7c3-35aa-5f0b-a5a8-02d099cf8273
-- title:
--   Mixed Fréchet derivatives commute for a twice continuously differentiable map
-- statement:
--   Let $\mathbb K$ be a nontrivially normed field with the real-or-complex-like structure required by Mathlib, and let $X,Y,Z$ be normed spaces over $\mathbb K$. Let $f:X\times Y\to Z$ be twice continuously Fréchet differentiable. Fix $x,a\in X$ and $y,b\in Y$, with $a,b$ the directions of differentiation, and write $D_X,D_Y$ for the partial Fréchet derivatives in the two arguments. Then
--
--   $$
--   D_X\bigl[x'\mapsto D_Y f(x',y)[b]\bigr](x)[a]
--   =
--   D_Y\bigl[y'\mapsto D_X f(x,y')[a]\bigr](y)[b].
--   $$
--
--   This gives the mixed-derivative symmetry used when rearranging differentiations in the variational calculus.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/ForMathlib/FDerivCurry.lean#L226-L249

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong, Tomáš Skřivan, Joseph Tooby-Smith
-/

/-!
# fderiv currying lemmas

Various lemmas related to fderiv on curried/uncurried functions.

-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem fderiv_swap [IsRCLikeNormedField 𝕜] (f : X → Y → Z) (x dx : X) (y dy : Y)
    (hf : ContDiff 𝕜 2 ↿f) :
    fderiv 𝕜 (fun x' => fderiv 𝕜 (fun y' => f x' y') y dy) x dx
    =
    fderiv 𝕜 (fun y' => fderiv 𝕜 (fun x' => f x' y') x dx) y dy := by sorry
