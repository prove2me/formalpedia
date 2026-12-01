-- Prove2me | Theorems.hex_5a.hex_20.Thm_KKPSpectral_BN_F_nonneg
-- name    : KKPSpectral.BN.F_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:51.495311+00:00
-- url     : https://prove2.me/theorems/5a20fc33-d1fd-5a8f-a519-c466beb387aa
-- title:
--   BN: F nonneg
-- statement:
--   The BN construction uses the F nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L64-L66
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L64-L66

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.F_nonneg (hA : A.IsHermitian) : 0 ≤ F hA := by sorry

alias «BN».«F_nonneg» := KKPSpectral.BN.F_nonneg
