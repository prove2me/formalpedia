-- Prove2me | Theorems.hex_5d.hex_9f.Thm_BN_lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- name    : BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:57.777667+00:00
-- url     : https://prove2.me/theorems/5d9f0895-c3e3-4ef8-b16d-8e4aafba2e38
-- title:
--   BN: lambda Second nonneg of rayleigh On Span Pair nonneg
-- statement:
--   If the Rayleigh form is nonnegative on the coordinate 2-plane, then
--   `0 ≤ lambdaSecond`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L271-L276
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L271-L276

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

theorem BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j)
    (hnn : ∀ t ∈ rayleighOnSpanPair A i j, 0 ≤ t) :
    0 ≤ lambdaSecond hA := by sorry
