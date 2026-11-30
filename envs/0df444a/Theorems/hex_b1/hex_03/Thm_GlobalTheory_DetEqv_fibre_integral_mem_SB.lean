-- Prove2me | Theorems.hex_b1.hex_03.Thm_GlobalTheory_DetEqv_fibre_integral_mem_SB
-- name    : GlobalTheory.DetEqv.fibre_integral_mem_SB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:08.731343+00:00
-- url     : https://prove2.me/theorems/b103c9af-0be5-45cd-81f1-7761e5325372
-- title:
--   Det Eqv: fibre integral mem SB
-- statement:
--   The Det Eqv construction uses the fibre integral mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSBEventuallySliceEq.lean#L57-L61

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DetEqv
open Set Filter Topology

theorem GlobalTheory.DetEqv.fibre_integral_mem_SB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : MeasureTheory.Measure k) [ν.IsAddHaarMeasure]
    (Z : Type) [TopologicalSpace Z] (p : ℕ) (Φ : (Fin p → k) × Z → ℂ), Φ ∈ GlobalTheory.SplitWeil.SB ((Fin p → k) × Z) →
      (fun z : Z => ∫ u, Φ (u, z) ∂(MeasureTheory.Measure.pi fun _ : Fin p => ν)) ∈ GlobalTheory.SplitWeil.SB Z := by sorry
