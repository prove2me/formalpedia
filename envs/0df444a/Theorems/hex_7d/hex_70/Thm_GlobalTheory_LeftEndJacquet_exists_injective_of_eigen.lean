-- Prove2me | Theorems.hex_7d.hex_70.Thm_GlobalTheory_LeftEndJacquet_exists_injective_of_eigen
-- name    : GlobalTheory.LeftEndJacquet.exists_injective_of_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:29:30.058491+00:00
-- url     : https://prove2.me/theorems/7d700cce-2646-5f3d-8abd-98ca5147e373
-- title:
--   Left End Jacquet: exists injective of eigen
-- statement:
--   The Left End Jacquet construction uses the exists injective of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L112-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L112-L150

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

theorem GlobalTheory.LeftEndJacquet.exists_injective_of_eigen : ∀ {G V V₂ X X₂ : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X₂] [Module ℂ X₂]
    (ρ : Representation ℂ G V) (ρ₂ : Representation ℂ G V₂) (σ : Representation ℂ G X)
    (σ₂ : Representation ℂ G X₂) (z : G), (∀ g, g * z = z * g) → ∀ (a : ℂ) (p : ρ.IntertwiningMap σ),
    (∀ y, ∃ v, ρ z v = a • v ∧ p v = y) → (∀ v, ρ z v = a • v → p v = 0 → v = 0) →
    ∀ (ι : ρ.IntertwiningMap ρ₂), Function.Injective ι → ∀ (p₂ : ρ₂.IntertwiningMap σ₂),
    (∀ v, ρ₂ z v = a • v → p₂ v = 0 → v = 0) → ∃ φ : σ.IntertwiningMap σ₂, Function.Injective φ := by sorry
