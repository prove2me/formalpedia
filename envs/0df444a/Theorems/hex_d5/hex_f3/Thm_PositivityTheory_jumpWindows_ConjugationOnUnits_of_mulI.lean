-- Prove2me | Theorems.hex_d5.hex_f3.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_of_mulI
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.of_mulI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:10.149895+00:00
-- url     : https://prove2.me/theorems/d5f3120a-3559-54a0-a4d4-116f35b1d4a3
-- title:
--   Conjugation On Units: of mul I
-- statement:
--   The Conjugation On Units construction uses the of mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L16-L16

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.of_mulI (M N : LieI ι a) : Matrix.of (mulI M N) = Matrix.of M * Matrix.of N := by sorry
