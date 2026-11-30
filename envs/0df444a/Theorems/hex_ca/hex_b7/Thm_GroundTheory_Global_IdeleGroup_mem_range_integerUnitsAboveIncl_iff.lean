-- Prove2me | Theorems.hex_ca.hex_b7.Thm_GroundTheory_Global_IdeleGroup_mem_range_integerUnitsAboveIncl_iff
-- name    : GroundTheory.Global.IdeleGroup.mem_range_integerUnitsAboveIncl_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:08:11.456758+00:00
-- url     : https://prove2.me/theorems/cab7ecdb-a90b-4868-a187-17e23a7c3767
-- title:
--   Idele Group: mem range integer Units Above Incl iff
-- statement:
--   The Idele Group construction uses the mem range integer Units Above Incl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/IntegerUnits.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/IntegerUnits.lean#L48-L60

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K]

theorem GroundTheory.Global.IdeleGroup.mem_range_integerUnitsAboveIncl_iff (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) :
    y ∈ (integerUnitsAboveIncl v).range ↔ ∀ w : PlacesOver L v,
      (y w : w.1.adicCompletion L) ∈ w.1.adicCompletionIntegers L ∧
        ((y w)⁻¹ : (w.1.adicCompletion L)ˣ).val ∈ w.1.adicCompletionIntegers L := by sorry
