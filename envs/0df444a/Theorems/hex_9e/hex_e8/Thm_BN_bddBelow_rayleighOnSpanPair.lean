-- Prove2me | Theorems.hex_9e.hex_e8.Thm_BN_bddBelow_rayleighOnSpanPair
-- name    : BN.bddBelow_rayleighOnSpanPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:43.479508+00:00
-- url     : https://prove2.me/theorems/9ee8611a-ec70-5ee8-bf4c-aa92254d265d
-- title:
--   BN: bdd Below rayleigh On Span Pair
-- statement:
--   The BN construction uses the bdd Below rayleigh On Span Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L239-L257
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L239-L257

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

theorem BN.bddBelow_rayleighOnSpanPair {i j : n} :
    BddBelow (rayleighOnSpanPair A i j) := by sorry
