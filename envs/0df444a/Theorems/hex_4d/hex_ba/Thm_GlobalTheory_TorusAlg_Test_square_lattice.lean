-- Prove2me | Theorems.hex_4d.hex_ba.Thm_GlobalTheory_TorusAlg_Test_square_lattice
-- name    : GlobalTheory.TorusAlg.Test.square_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:37.534542+00:00
-- url     : https://prove2.me/theorems/4dba926e-3f1d-40e7-b465-05fa2e3c1161
-- title:
--   Test: square lattice
-- statement:
--   The Test construction uses the square lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L70-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L70-L131

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
open GlobalTheory GlobalTheory.TorusAlg GlobalTheory.TorusAlg.Test

theorem GlobalTheory.TorusAlg.Test.square_lattice (H : TorusAlgebraic) :
    ∃ (P : Out.PolAV (Sp ℂ)) (th : P.L.Sec) (f : P.A ⟶ P.A), P.g = 1 ∧ IsMonHom f ∧ f ≠ 𝟙 _ ∧
      (∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, x ≠ 1 ∧ x * x = 1) ∧
      (∃ (i : P.L.ι) (x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A), valAt' x.left (P.L.U i) (th.f i) ≠ 0) ∧
      ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, (x ≫ f ≫ f) * x = 1 := by sorry
