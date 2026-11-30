-- Prove2me | Theorems.hex_b7.hex_57.Thm_GlobalTheory_InfCharExt_kset_sub_ujset
-- name    : GlobalTheory.InfCharExt.kset_sub_ujset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:03:58.22294+00:00
-- url     : https://prove2.me/theorems/b757cfa4-be9a-56af-a896-420ab1ca244a
-- title:
--   Inf Char Ext: kset sub ujset
-- statement:
--   The Inf Char Ext construction uses the kset sub ujset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfinitesimalCharacterExtension.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfinitesimalCharacterExtension.lean#L13-L19

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtensionStatement
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_df.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.InfCharExt
variable {n : ℕ}

theorem GlobalTheory.InfCharExt.kset_sub_ujset (ε : Fin n → Bool) : ∀ g ∈ Kset ε, g ∈ UJset ε := by sorry
