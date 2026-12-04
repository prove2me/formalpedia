-- Prove2me | Theorems.hex_d5.hex_3a.Thm_GlobalTheory_LeftEndJacquet_exists_injective_of_extTensor
-- name    : GlobalTheory.LeftEndJacquet.exists_injective_of_extTensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:29:30.663617+00:00
-- url     : https://prove2.me/theorems/d53a094d-3b24-50f4-98a5-68b8e1f4aa84
-- title:
--   Left End Jacquet: exists injective of ext Tensor
-- statement:
--   The Left End Jacquet construction uses the exists injective of ext Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L88-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L88-L110

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolateStatement
import Definitions.hex_ac.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacterStatement
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeftEndJacquet

theorem GlobalTheory.LeftEndJacquet.exists_injective_of_extTensor : ∀ {H K V W : Type} [Group H] [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : Representation ℂ H ℂ) (π₁ : Representation ℂ K V) (π₂ : Representation ℂ K W)
    (φ : (extTensor ψ π₁).IntertwiningMap (extTensor ψ π₂)), Function.Injective φ →
    ∃ φ' : π₁.IntertwiningMap π₂, Function.Injective φ' := by sorry
