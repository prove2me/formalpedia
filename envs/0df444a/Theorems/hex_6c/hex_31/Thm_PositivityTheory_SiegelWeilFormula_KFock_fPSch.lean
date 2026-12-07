-- Prove2me | Theorems.hex_6c.hex_31.Thm_PositivityTheory_SiegelWeilFormula_KFock_fPSch
-- name    : PositivityTheory.SiegelWeilFormula.KFock.fPSch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:57.037676+00:00
-- url     : https://prove2.me/theorems/6c313ed4-f468-537b-9eef-40c391752e72
-- title:
--   KFock: f PSch
-- statement:
--   The KFock construction uses the f PSch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockSpaces/PiProdSch.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockSpaces/PiProdSch.lean#L14-L18

import Definitions.hex_3f.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_PiProdSchAlt
import Definitions.hex_8f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_EvXTemperate
import Definitions.hex_8e.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_PiProdSch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock

theorem PositivityTheory.SiegelWeilFormula.KFock.fPSch {m n : ℕ} (P : PositivityTheory.Rg.Sw.PX m n) {c : ℝ} (hc : 0 < c) :
    ∃ S : 𝓢(Fin m → Fin n → ℂ, ℂ), ∀ x, S x = PositivityTheory.Rg.Sw.evX P x * PositivityTheory.Rg.Sw.gs c x := by sorry
