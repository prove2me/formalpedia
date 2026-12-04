-- Prove2me | Theorems.hex_99.hex_31.Thm_GlobalTheory_LeftEndJacquet_isIrreducible_of_injective
-- name    : GlobalTheory.LeftEndJacquet.isIrreducible_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:29:36.291349+00:00
-- url     : https://prove2.me/theorems/99317224-4e56-5090-8618-dea3c5b192cb
-- title:
--   Left End Jacquet: is Irreducible of injective
-- statement:
--   The Left End Jacquet construction uses the is Irreducible of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L31-L59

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

theorem GlobalTheory.LeftEndJacquet.isIrreducible_of_injective : ∀ {K V W : Type} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ K V) (π₂ : Representation ℂ K W) [Nontrivial V], π₂.IsIrreducible →
    ∀ (φ : π₁.IntertwiningMap π₂), Function.Injective φ → π₁.IsIrreducible := by sorry
