-- Prove2me | Theorems.hex_a2.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:04:12.219184+00:00
-- url     : https://prove2.me/theorems/a2c0311f-827d-49aa-b066-df3bdd8145ad
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly C 5dbf76de93e7: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly C 5dbf76de
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly C 5dbf76de93e7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly C 5dbf76de93e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L39-L46

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7 {a : Ω} {v : ℂ} (h : IsValueAt y a z v) :
    ValPoly y z (C a : MvPolynomial σ Ω) (C v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«valPoly_C» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7
