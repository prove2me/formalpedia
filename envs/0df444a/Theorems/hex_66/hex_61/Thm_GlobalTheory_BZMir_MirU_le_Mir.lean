-- Prove2me | Theorems.hex_66.hex_61.Thm_GlobalTheory_BZMir_MirU_le_Mir
-- name    : GlobalTheory.BZMir.MirU_le_Mir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:27:19.233755+00:00
-- url     : https://prove2.me/theorems/66617d71-4ea7-5dce-a184-27d9a7c212a3
-- title:
--   BZMir: Mir U le Mir
-- statement:
--   The BZMir construction uses the Mir U le Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L87-L98

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep
open GlobalTheory GlobalTheory.BZMir
variable (k : Type) [Field k]

theorem GlobalTheory.BZMir.MirU_le_Mir (n : ℕ) : MirU k n ≤ Mir k n := by sorry
