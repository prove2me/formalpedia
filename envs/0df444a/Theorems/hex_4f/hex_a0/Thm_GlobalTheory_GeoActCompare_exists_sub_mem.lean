-- Prove2me | Theorems.hex_4f.hex_a0.Thm_GlobalTheory_GeoActCompare_exists_sub_mem
-- name    : GlobalTheory.GeoActCompare.exists_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:41.596136+00:00
-- url     : https://prove2.me/theorems/4fa06bc2-4b29-5d9b-891d-3ec8ea6705d9
-- title:
--   Geo Act Compare: exists sub mem
-- statement:
--   The Geo Act Compare construction uses the exists sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L39-L42

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}

theorem GlobalTheory.GeoActCompare.exists_sub_mem (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) (s : Formalism.L2.Herm.intAf F E) :
    ∃ a : 𝓞 E, s - oToS F E a ∈ idS F I := by sorry
