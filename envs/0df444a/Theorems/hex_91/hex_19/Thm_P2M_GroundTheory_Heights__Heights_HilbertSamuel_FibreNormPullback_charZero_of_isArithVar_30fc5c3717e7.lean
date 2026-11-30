-- Prove2me | Theorems.hex_91.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_charZero_of_isArithVar_30fc5c3717e7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_charZero_of_isArithVar_30fc5c3717e7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:33.773054+00:00
-- url     : https://prove2.me/theorems/9119663b-898a-4170-846c-be3785031e6a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback char Zero of is Arith Var 30fc5c3717e7: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback char Zero of is Ar
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback char Zero of is Arith Var 30fc5c3717e7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback char Zero of is Arith Var 30fc5c3717e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L15-L23

import Mathlib
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_84.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormRoots
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_95.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormPullback

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_charZero_of_isArithVar_30fc5c3717e7 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {d : ℕ} (hV : IsArithVar (mCoordIdeal y) d) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPullback».«charZero_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_charZero_of_isArithVar_30fc5c3717e7
