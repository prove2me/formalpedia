-- Prove2me | Theorems.hex_58.hex_9e.Thm_GlobalTheory_Mem_Chr_HChar_unrAt_iff
-- name    : GlobalTheory.Mem.Chr.HChar.unrAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:35:04.831132+00:00
-- url     : https://prove2.me/theorems/589e3ba8-08e2-4896-9390-992fa64beaae
-- title:
--   HChar: unr At iff
-- statement:
--   The HChar construction uses the unr At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L114-L122

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable (L : Type) [Field L] [NumberField L]
variable {L}
open GlobalTheory.Mem.Chr.HChar
variable (χ : HChar L)

theorem GlobalTheory.Mem.Chr.HChar.unrAt_iff (v : HeightOneSpectrum (𝓞 L)) : χ.UnrAt v ↔ χ.LevelLe v 0 := by sorry
