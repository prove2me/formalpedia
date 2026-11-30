-- Prove2me | Theorems.hex_74.hex_51.Thm_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber_integral
-- name    : GlobalTheory.DetEqv.Transl.map_eq_zero_of_fiber_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:53.854136+00:00
-- url     : https://prove2.me/theorems/745112a4-b047-5b50-9c7d-6ccf6577d367
-- title:
--   Transl: map eq zero of fiber integral
-- statement:
--   The Transl construction uses the map eq zero of fiber integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L152-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L152-L169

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

theorem GlobalTheory.DetEqv.Transl.map_eq_zero_of_fiber_integral : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : MeasureTheory.Measure k) [ν.IsAddHaarMeasure]
    (Z : Type) [TopologicalSpace Z] (p : ℕ) (L : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z) →ₗ[ℂ] ℂ),
      (∀ (c : Fin p → k) (Φ Φ' : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z)),
        (∀ (u : Fin p → k) (z : Z), (Φ' : (Fin p → k) × Z → ℂ) (u, z) = (Φ : (Fin p → k) × Z → ℂ) (u + c, z)) → L Φ' = L Φ) →
      ∀ Φ : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z),
        (∀ z : Z, ∫ u, (Φ : (Fin p → k) × Z → ℂ) (u, z) ∂(MeasureTheory.Measure.pi fun _ : Fin p => ν) = 0) → L Φ = 0 := by sorry
