-- Prove2me | Theorems.hex_7a.hex_d2.Thm_GlobalTheory_algebraMap_ringOfIntegers_tower_mul_eq_smul
-- name    : GlobalTheory.algebraMap_ringOfIntegers_tower_mul_eq_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:18:04.423575+00:00
-- url     : https://prove2.me/theorems/7ad2689e-8009-43ac-b25f-3c36355b551e
-- title:
--   Global Theory: algebra Map ring Of Integers tower mul eq smul
-- statement:
--   The Global Theory construction uses the algebra Map ring Of Integers tower mul eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorA.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorA.lean#L76-L79

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOverStatement
import Definitions.hex_7c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularLiftOfUnimodularMod
import Definitions.hex_28.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealPrimitiveLocalGeneratorA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
open Formalism.L2.SG.Pf.LatEx

theorem GlobalTheory.algebraMap_ringOfIntegers_tower_mul_eq_smul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (π : 𝓞 F) (z : E) :
    algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) π) * z = (algebraMap (𝓞 F) F π) • z := by sorry
