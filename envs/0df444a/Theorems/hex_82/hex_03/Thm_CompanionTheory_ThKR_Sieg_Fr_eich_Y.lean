-- Prove2me | Theorems.hex_82.hex_03.Thm_CompanionTheory_ThKR_Sieg_Fr_eich_Y
-- name    : CompanionTheory.ThKR.Sieg.Fr.eich_Y
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:12:16.045157+00:00
-- url     : https://prove2.me/theorems/82036f10-01c0-5230-9889-df560c0ee603
-- title:
--   Fr: eich Y
-- statement:
--   The Fr construction uses the eich Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelMod.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelMod.lean#L105-L109

import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_d9.hex_e5.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}

theorem CompanionTheory.ThKR.Sieg.Fr.eich_Y (h : Fr s J X Y) {Z : Matrix (Fin n) (Fin k) R} (hZ : cT s Y * J * Z = 0) (c : Matrix (Fin k) (Fin k) R) :
    eich s J X Z c * Y = Y + Z + X * c := by sorry
