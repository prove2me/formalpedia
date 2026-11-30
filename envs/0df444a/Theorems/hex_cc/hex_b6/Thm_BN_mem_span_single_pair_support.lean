-- Prove2me | Theorems.hex_cc.hex_b6.Thm_BN_mem_span_single_pair_support
-- name    : BN.mem_span_single_pair_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:01.791136+00:00
-- url     : https://prove2.me/theorems/ccb62bcf-aa85-4bea-95dc-e46a0397ea6d
-- title:
--   BN: mem span single pair support
-- statement:
--   The BN construction uses the mem span single pair support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L289-L293
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L289-L293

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

theorem BN.mem_span_single_pair_support {i j : n} {x : n → ℝ}
    (hx : x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)))
    {v : n} (hvi : v ≠ i) (hvj : v ≠ j) : x v = 0 := by sorry
