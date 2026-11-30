-- Prove2me | Theorems.hex_87.hex_a9.Thm_P2M_GlobalTheory_DetEqv_Transl_fiber_integral__be478c9983a2
-- name    : P2M_GlobalTheory_DetEqv_Transl_fiber_integral__be478c9983a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:20.775735+00:00
-- url     : https://prove2.me/theorems/87a9866c-f2fe-5c39-9f9f-1bb4792e9c91
-- title:
--   P2 M Global Theory Det Eqv Transl fiber integral  be478c9983a2: P2 M Global Theory Det Eqv Transl fiber integral  be478c9983a2
-- statement:
--   The P2 M Global Theory Det Eqv Transl fiber integral  be478c9983a2 construction uses the P2 M Global Theory Det Eqv Transl fiber integral  be478c9983a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L104-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L104-L119

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]
variable [T2Space A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
omit [TopologicalSpace Z]

theorem P2M_GlobalTheory_DetEqv_Transl_fiber_integral__be478c9983a2 {U : AddSubgroup A} (hUo : IsOpen (U : Set A)) (hUc : IsCompact (U : Set A))
    {G : A × Z → ℂ} (T : Finset (A ⧸ U))
    (hT : ∀ y : A × Z, G y = ∑ q ∈ T, G (q.out, y.2) * (U : Set A).indicator (fun _ => (1 : ℂ)) (y.1 - q.out))
    (z : Z) : ∫ a, G (a, z) ∂μ = (∑ q ∈ T, G (q.out, z)) * (μ.real (U : Set A) : ℂ) := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«fiber_integral'» := P2M_GlobalTheory_DetEqv_Transl_fiber_integral__be478c9983a2
