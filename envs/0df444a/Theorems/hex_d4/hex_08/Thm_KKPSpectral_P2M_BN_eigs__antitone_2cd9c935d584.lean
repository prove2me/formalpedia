-- Prove2me | Theorems.hex_d4.hex_08.Thm_KKPSpectral_P2M_BN_eigs__antitone_2cd9c935d584
-- name    : KKPSpectral.P2M_BN_eigs__antitone_2cd9c935d584
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:45.717067+00:00
-- url     : https://prove2.me/theorems/d4085569-be91-532d-a3b9-10e811ca460f
-- title:
--   KKPSpectral: P2 M BN eigs  antitone 2cd9c935d584
-- statement:
--   The KKPSpectral construction uses the P2 M BN eigs  antitone 2cd9c935d584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L36-L37
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L36-L37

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

theorem KKPSpectral.P2M_BN_eigs__antitone_2cd9c935d584 (hA : A.IsHermitian) : Antitone (eigs₀ hA) := by sorry

alias «BN».«eigs₀_antitone» := KKPSpectral.P2M_BN_eigs__antitone_2cd9c935d584
