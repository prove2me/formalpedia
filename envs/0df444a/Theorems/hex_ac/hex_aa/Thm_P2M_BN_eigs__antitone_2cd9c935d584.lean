-- Prove2me | Theorems.hex_ac.hex_aa.Thm_P2M_BN_eigs__antitone_2cd9c935d584
-- name    : P2M_BN_eigs__antitone_2cd9c935d584
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:59:10.430128+00:00
-- url     : https://prove2.me/theorems/acaa9710-2d72-54f3-8176-05ebc194b5e9
-- title:
--   P2 M BN eigs  antitone 2cd9c935d584: P2 M BN eigs  antitone 2cd9c935d584
-- statement:
--   The P2 M BN eigs  antitone 2cd9c935d584 construction uses the P2 M BN eigs  antitone 2cd9c935d584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L34-L35
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L34-L35

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem P2M_BN_eigs__antitone_2cd9c935d584 (hA : A.IsHermitian) : Antitone (eigs₀ hA) := by sorry

alias «BN».«eigs₀_antitone» := P2M_BN_eigs__antitone_2cd9c935d584
