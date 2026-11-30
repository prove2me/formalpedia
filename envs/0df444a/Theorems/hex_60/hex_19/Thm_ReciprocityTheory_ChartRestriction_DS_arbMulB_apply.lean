-- Prove2me | Theorems.hex_60.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_arbMulB_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.arbMulB_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:28.710164+00:00
-- url     : https://prove2.me/theorems/60190de1-6a3e-54ad-9298-a702df5579b4
-- title:
--   DS: arb Mul B apply
-- statement:
--   The DS construction uses the arb Mul B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryB.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/ArbitraryB.lean#L28-L28

import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff Convolution
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_14
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.arbMulB_apply (a b : Matrix (Fin n) (Fin n) ℂ) : arbMulB n a b = a * b := by sorry
