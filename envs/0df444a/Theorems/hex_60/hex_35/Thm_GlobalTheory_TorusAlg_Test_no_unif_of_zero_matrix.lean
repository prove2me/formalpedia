-- Prove2me | Theorems.hex_60.hex_35.Thm_GlobalTheory_TorusAlg_Test_no_unif_of_zero_matrix
-- name    : GlobalTheory.TorusAlg.Test.no_unif_of_zero_matrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:52:23.637052+00:00
-- url     : https://prove2.me/theorems/60355a57-d06a-491a-a370-20652c8a050e
-- title:
--   Test: no unif of zero matrix
-- statement:
--   The Test construction uses the no unif of zero matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L57-L68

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

theorem GlobalTheory.TorusAlg.Test.no_unif_of_zero_matrix {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} (u : HolUnif A L 1) :
    ¬ ∀ z, z ∈ u.Λ ↔ ∃ m n : Fin 1 → ℤ,
      z = (fun i => (m i : ℂ)) + (0 : Matrix (Fin 1) (Fin 1) ℂ).mulVec (fun i => (n i : ℂ)) := by sorry
