-- Prove2me | Theorems.hex_6f.hex_a3.Thm_MomentComparison_complexNoise_contract
-- name    : MomentComparison.complexNoise_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T10:58:38.790523+00:00
-- url     : https://prove2.me/theorems/6fa36995-24ee-4091-856e-4943dc1635a7
-- title:
--   Moment Comparison: complex Noise contract
-- statement:
--   Complex hypercontractivity on the lens for conjugate exponents.
--
--   Source: https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/MomentComparison/Hypercontractivity.lean#L167-L175
-- source:
--   https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/MomentComparison/Hypercontractivity.lean#L167-L175

module
public import Definitions.hex_06.hex_2d.Def_MomentComparison_MomentNorm
public import Definitions.hex_61.hex_91.Def_MomentComparison_NoisePolynomial
public import Definitions.hex_4a.hex_13.Def_MomentComparison_TwoPointReduction
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
import all Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Definitions.hex_d4.hex_98.Def_MomentComparison_Hypercontractivity
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MomentComparison

theorem MomentComparison.complexNoise_contract {p : ℝ} (hp : 2 < p) {w : ℂ} (hw : inLens p w)
    {n : ℕ} (f : Cube n → ℂ) :
    complexMomentNorm p (complexNoise w f) ≤ complexMomentNorm (p / (p - 1)) f := by sorry
