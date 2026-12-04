-- Prove2me | Theorems.hex_a7.hex_05.Thm_GlobalTheory_HeckeLocVals_exists_inter_of_subfield
-- name    : GlobalTheory.HeckeLocVals.exists_inter_of_subfield
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:31:02.231547+00:00
-- url     : https://prove2.me/theorems/a705fb59-a3ac-5c8c-9c1a-523b655961d2
-- title:
--   Hecke Loc Vals: exists inter of subfield
-- statement:
--   The Hecke Loc Vals construction uses the exists inter of subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L33-L43

import Mathlib
import Definitions.hex_f1.hex_87.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExVal
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_62.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInterOfSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeLocVals
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeLocVals.exists_inter_of_subfield (C : Subfield ℂ) [FiniteDimensional ℚ C] :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ (C : Set ℂ) ⊆ M := by sorry
