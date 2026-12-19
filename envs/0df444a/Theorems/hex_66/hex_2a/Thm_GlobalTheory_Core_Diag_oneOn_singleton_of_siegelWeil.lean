-- Prove2me | Theorems.hex_66.hex_2a.Thm_GlobalTheory_Core_Diag_oneOn_singleton_of_siegelWeil
-- name    : GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:05:55.133817+00:00
-- url     : https://prove2.me/theorems/662a5d19-e81d-5390-9801-9020d3743fbe
-- title:
--   Diag: one On singleton of siegel Weil
-- statement:
--   The Diag construction uses the one On singleton of siegel Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankOnePairsFamilyBoundsOfSiegelWeil.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankOnePairsFamilyBoundsOfSiegelWeil.lean#L10-L17

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_e3.hex_13.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_Closed
import Definitions.hex_6b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepChoiceConstantsCOfSiegelWeilAtInfinity
import Definitions.hex_02.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeil
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneOnSingletonOfSiegelWeil
import Definitions.hex_2d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankOnePairsFamilyBoundsOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag

theorem GlobalTheory.Core.Diag.oneOn_singleton_of_siegelWeil :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent →
      ∀ c : ℝ, GlobalTheory.Core.Diag.OneOn {c} true ∧ GlobalTheory.Core.Diag.OneOn {c} false := by sorry
