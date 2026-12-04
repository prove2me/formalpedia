-- Prove2me | Theorems.hex_a3.hex_77.Thm_GlobalTheory_HeckeLocVals_locVals_of_even
-- name    : GlobalTheory.HeckeLocVals.locVals_of_even
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:58.7989+00:00
-- url     : https://prove2.me/theorems/a3779daa-7936-561c-9aef-6f2aed5b32eb
-- title:
--   Hecke Loc Vals: loc Vals of even
-- statement:
--   The Hecke Loc Vals construction uses the loc Vals of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L90-L103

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

theorem GlobalTheory.HeckeLocVals.locVals_of_even {I : Type} [Fintype I] {φ : I → E →+* ℂ} {c : I → ℤ} {χ : HChar E}
    (h : χ.HasInf φ (fun i => 2 * c i)) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ∀ v x, ((χ.loc v x : ℂˣ) : ℂ) ∈ M := by sorry
