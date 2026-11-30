-- Prove2me | Theorems.hex_b9.hex_98.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_mulI_apply
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.mulI_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:13.813141+00:00
-- url     : https://prove2.me/theorems/b998e50b-951e-5c72-9ecb-0d19fb46182f
-- title:
--   Conjugation On Units: mul I apply
-- statement:
--   The Conjugation On Units construction uses the mul I apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L18-L20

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

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.mulI_apply (M N : LieI ι a) (i k : Fin a) (l : ι) :
    mulI M N i k l = ∑ j, M i j l * N j k l := by sorry
