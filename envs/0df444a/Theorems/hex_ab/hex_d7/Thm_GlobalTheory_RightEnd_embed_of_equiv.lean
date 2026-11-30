-- Prove2me | Theorems.hex_ab.hex_d7.Thm_GlobalTheory_RightEnd_embed_of_equiv
-- name    : GlobalTheory.RightEnd.embed_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:19.420043+00:00
-- url     : https://prove2.me/theorems/abd7a9ab-5156-502f-a802-7bc3e909c477
-- title:
--   Right End: embed of equiv
-- statement:
--   The Right End construction uses the embed of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L143-L150

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.RightEnd.embed_of_equiv {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G Y} {τ : Representation ℂ G U} (φ : ρ.Equiv σ)
    (h : ∃ E : Y →ₗ[ℂ] U, Function.Injective E ∧ ∀ l x, E (σ l x) = τ l (E x)) :
    ∃ E : V →ₗ[ℂ] U, Function.Injective E ∧ ∀ l x, E (ρ l x) = τ l (E x) := by sorry
