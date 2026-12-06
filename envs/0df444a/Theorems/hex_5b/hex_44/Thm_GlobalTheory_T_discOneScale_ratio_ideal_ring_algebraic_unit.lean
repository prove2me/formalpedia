-- Prove2me | Theorems.hex_5b.hex_44.Thm_GlobalTheory_T_discOneScale_ratio_ideal_ring_algebraic_unit
-- name    : GlobalTheory.T.discOneScale_ratio_ideal_ring_algebraic_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:17.81507+00:00
-- url     : https://prove2.me/theorems/5b4400c7-9b5f-55dc-8c92-6a8d3bbe24c8
-- title:
--   T: disc One Scale ratio ideal ring algebraic unit
-- statement:
--   The T construction uses the disc One Scale ratio ideal ring algebraic unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnit
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.discOneScale_ratio_ideal_ring_algebraic_unit : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ δ₀ : ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ₀ ^ 12 = GlobalTheory.MomOne.discr D.host.d → ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → Nat.Coprime (Ideal.absNorm cc) q → δ / δ₀ ∈ Qbar ∧ ∀ ι : ℂ ≃+* ℂ_[q], ‖ι (δ / δ₀)‖ = 1 := by sorry
