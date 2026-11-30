-- Prove2me | Theorems.hex_bb.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isWeightedHomogeneous_iff_4ae8da8b4a48
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isWeightedHomogeneous_iff_4ae8da8b4a48
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:17.801176+00:00
-- url     : https://prove2.me/theorems/bbd6f80f-d351-5434-af8b-fe2634a64f48
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Weighted Homogeneous iff 4ae8da8b4a48: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Weighted Homogeneous
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Weighted Homogeneous iff 4ae8da8b4a48 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Weighted Homogeneous iff 4ae8da8b4a48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L103-L124

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {κ : Type} [Fintype κ]
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isWeightedHomogeneous_iff_4ae8da8b4a48 (f : MvPolynomial (Ix κ) ℚ) (m : Unit → ℕ) :
    IsWeightedHomogeneous (blockWeight (GlobalTheory κ)) f m ↔ f.IsHomogeneous (m ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«isWeightedHomogeneous_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isWeightedHomogeneous_iff_4ae8da8b4a48
