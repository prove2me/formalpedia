-- Prove2me | Theorems.hex_51.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_det_indicator_4b8b73ed3ff2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_det_indicator_4b8b73ed3ff2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:41.24187+00:00
-- url     : https://prove2.me/theorems/510fdbd9-7096-5eaa-95d0-361bd9c33fab
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul det indicator 4b8b73ed3ff2: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul det indicato
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul det indicator 4b8b73ed3ff2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Span sum prod mul det indicator 4b8b73ed3ff2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerSpan.lean#L13-L34

import Mathlib
import Definitions.hex_f7.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerSpan
import Definitions.hex_bf.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerSpan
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerSpan

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_det_indicator_4b8b73ed3ff2 {R : Type} [CommRing R] {s N : ℕ} (M : Matrix (Fin s) (Fin N) R)
    (t : Fin s → Fin N) :
    ∑ c : Fin s → Fin N, (∏ a, M a (c a)) *
        (Matrix.of fun a j => if c a = t j then (1 : R) else 0).det =
      (Matrix.of fun a j => M a (t j)).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerSpan».«sum_prod_mul_det_indicator» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerSpan_sum_prod_mul_det_indicator_4b8b73ed3ff2
