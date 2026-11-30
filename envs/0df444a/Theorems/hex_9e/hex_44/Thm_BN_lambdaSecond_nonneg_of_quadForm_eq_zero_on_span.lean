-- Prove2me | Theorems.hex_9e.hex_44.Thm_BN_lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- name    : BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:47:37.048829+00:00
-- url     : https://prove2.me/theorems/9e446b72-7dbe-43d0-b47b-05ab8d034fc3
-- title:
--   BN: lambda Second nonneg of quad Form eq zero on span
-- statement:
--   If the quadratic form vanishes on `span {e i, e j}`, then `0 ≤ lambdaSecond`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L279-L287
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L279-L287

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j)
    (h0 : ∀ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) →
        x ⬝ᵥ A *ᵥ x = 0) :
    0 ≤ lambdaSecond hA := by sorry
