-- Prove2me | Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
-- name    : GlobalTheory.Mem.Chr.HChar.val_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:37:02.542308+00:00
-- url     : https://prove2.me/theorems/c5067bbb-1602-47ef-89e9-e46d8f24be67
-- title:
--   HChar: val eq
-- statement:
--   The HChar construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L124-L133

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

theorem GlobalTheory.Mem.Chr.HChar.val_eq {v : HeightOneSpectrum (𝓞 L)} (h : χ.UnrAt v) (x : (v.adicCompletion L)ˣ) (hx : IsUnifAt v x) :
    χ.loc v x = χ.val v := by sorry
