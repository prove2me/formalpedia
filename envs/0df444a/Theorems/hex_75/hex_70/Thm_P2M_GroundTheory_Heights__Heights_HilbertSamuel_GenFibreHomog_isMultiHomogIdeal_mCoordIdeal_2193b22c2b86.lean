-- Prove2me | Theorems.hex_75.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomogIdeal_mCoordIdeal_2193b22c2b86
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomogIdeal_mCoordIdeal_2193b22c2b86
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:07.442136+00:00
-- url     : https://prove2.me/theorems/757022fc-d34a-5ce5-a2ab-d7e72bbd5f1a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog Ideal m Coord Ideal 2193b22c2b86: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog Id
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog Ideal m Coord Ideal 2193b22c2b86 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Multi Homog Ideal m Coord Ideal 2193b22c2b86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L46-L54

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomogIdeal_mCoordIdeal_2193b22c2b86 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) :
    NumbersDVR.IsMultiHomogIdeal (R := ℤ) (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenFibreHomog».«isMultiHomogIdeal_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomogIdeal_mCoordIdeal_2193b22c2b86
