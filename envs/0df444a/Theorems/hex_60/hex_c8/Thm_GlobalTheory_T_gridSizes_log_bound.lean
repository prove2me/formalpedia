-- Prove2me | Theorems.hex_60.hex_c8.Thm_GlobalTheory_T_gridSizes_log_bound
-- name    : GlobalTheory.T.gridSizes_log_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:15.536292+00:00
-- url     : https://prove2.me/theorems/60c8b31e-9b25-5b23-b7ec-317838153331
-- title:
--   T: grid Sizes log bound
-- statement:
--   The T construction uses the grid Sizes log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridSizesLogBoundStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridSizesLogBoundStatement.lean#L9-L12

import Mathlib
import Definitions.hex_d8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSizesLogBound
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_8f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSizesLogBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.SqTop GlobalTheory.FunObj.SqNum Formalism.BasicNotions GlobalTheory.ChiGrid
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gridSizes_log_bound : ∀ c : ℝ, GBig fun {D} _ _ {sc} G _ C x b => ∀ (i j : Fin D.R.m) (s : ℕ), 1 ≤ s → s ≤ halfRank D i j →
    c * (Module.finrank ℚ D.host.E : ℝ) + Real.log |((discr D.host.E : ℤ) : ℝ)| + 2 * Real.log (levQ G.pl) +
      ∑ τ, Real.log (1 + ((kap D sc.cGap i j s τ : ℝ) + s)) ≤ bTH D C x b := by sorry
