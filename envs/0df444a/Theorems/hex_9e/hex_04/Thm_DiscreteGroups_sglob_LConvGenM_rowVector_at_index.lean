-- Prove2me | Theorems.hex_9e.hex_04.Thm_DiscreteGroups_sglob_LConvGenM_rowVector_at_index
-- name    : DiscreteGroups.sglob.LConvGenM.rowVector_at_index
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:03:24.009045+00:00
-- url     : https://prove2.me/theorems/9e04aa7f-d3ea-5b0d-a725-05c26b03961d
-- title:
--   LConv Gen M: row Vector at index
-- statement:
--   The LConv Gen M construction uses the row Vector at index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L70-L71

import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k)

theorem DiscreteGroups.sglob.LConvGenM.rowVector_at_index : vrow j hj hj1 ξ (i0 j hj hj1) = ξ (i0 j hj hj1) - 1 := by sorry
