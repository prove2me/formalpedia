-- Prove2me | Theorems.hex_af.hex_20.Thm_GlobalTheory_PrinTwo_Spher_act_one
-- name    : GlobalTheory.PrinTwo.Spher.act_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:00.473778+00:00
-- url     : https://prove2.me/theorems/af2060c7-1061-46e3-842f-891ff1f809d6
-- title:
--   Spher: act one
-- statement:
--   The Spher construction uses the act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L24-L41

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_ParahoricVec_act_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))

theorem GlobalTheory.PrinTwo.Spher.act_one (μ₁ μ₂ : kˣ →* ℂˣ) (p : parab k E₂) :
    ((twist ((extTensor (detRep (Fin 1) μ₁) (detRep (Fin 1) μ₂)).comp
        (leviTwo k (Fin 1) (Fin 1)).symm.toMonoidHom) (deltaHalf k (Two (Fin 1) (Fin 1)))).comp
      (leviProj k E₂)) p ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    (leftChar μ₁ μ₂ p : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by sorry
