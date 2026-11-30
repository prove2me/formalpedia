-- Prove2me | Theorems.hex_95.hex_a6.Thm_GlobalTheory_QuadricCount_sum_dot
-- name    : GlobalTheory.QuadricCount.sum_dot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:29:02.286757+00:00
-- url     : https://prove2.me/theorems/95a6f334-cd1e-53bb-bd05-7b68e3ba6adc
-- title:
--   Quadric Count: sum dot
-- statement:
--   The Quadric Count construction uses the sum dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardQuadricSubSqLe.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardQuadricSubSqLe.lean#L8-L30

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardQuadricSubSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.QuadricCount

theorem GlobalTheory.QuadricCount.sum_dot {k : Type} [Field k] [Fintype k] [DecidableEq k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive) (w : ι → k) :
    ∑ x : ι → k, ψ (x ⬝ᵥ w) = if w = 0 then ((Fintype.card k : ℂ) ^ Fintype.card ι) else 0 := by sorry
