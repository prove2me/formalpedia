-- Prove2me | Theorems.hex_5c.hex_38.Thm_GlobalTheory_SUtoU_lowCh_sub_const
-- name    : GlobalTheory.SUtoU.lowCh_sub_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:28:13.276372+00:00
-- url     : https://prove2.me/theorems/5c38243f-2ed7-55c7-9858-5046a3bd4645
-- title:
--   SUto U: low Ch sub const
-- statement:
--   The SUto U construction uses the low Ch sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraParameterDescent.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraParameterDescent.lean#L29-L33

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_3c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralActionStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRepStatement
import Definitions.hex_1a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtensionStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_8a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtensionStatement
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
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
noncomputable section
open GlobalTheory GlobalTheory.SUtoU
variable {n : ℕ}

theorem GlobalTheory.SUtoU.lowCh_sub_const (ε : Fin n → Bool) (lam : Fin n → ℝ) (c : ℝ) :
    lowCh ε (fun a => lam a - c) = fun a => lowCh ε lam a - c := by sorry
