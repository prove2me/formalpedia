-- Prove2me | Theorems.hex_ca.hex_7c.Thm_GlobalTheory_HeckeLocVals_algType_of_even
-- name    : GlobalTheory.HeckeLocVals.algType_of_even
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:51.994043+00:00
-- url     : https://prove2.me/theorems/ca7cd7f9-4238-56ba-91cc-c57b6329da5f
-- title:
--   Hecke Loc Vals: alg Type of even
-- statement:
--   The Hecke Loc Vals construction uses the alg Type of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L58-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean#L58-L88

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

theorem GlobalTheory.HeckeLocVals.algType_of_even {I : Type} [Fintype I] {φ : I → E →+* ℂ} {c : I → ℤ} {χ : HChar E}
    (h : χ.HasInf φ (fun i => 2 * c i)) : ∃ m : (E →+* ℂ) → ℤ, ∀ k : Eˣ,
      ((χ.inf k : ℂˣ) : ℂ) * ∏ ψ : E →+* ℂ, ((‖ψ (k : E)‖ : ℝ) : ℂ) ^ (((0 : ℝ)) : ℂ) = ∏ ψ : E →+* ℂ, ψ (k : E) ^ m ψ := by sorry
