-- Prove2me | Theorems.hex_91.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_support_ratDiv_d39a2115d415
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_support_ratDiv_d39a2115d415
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:48.921806+00:00
-- url     : https://prove2.me/theorems/91abfbc5-6196-5067-ad82-083d513c694b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof support rat Div d39a2115d415: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof support rat
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof support rat Div d39a2115d415 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof support rat Div d39a2115d415 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutLiesOver.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutLiesOver.lean#L66-L76

import Mathlib
import Definitions.hex_90.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutChartSection
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_69.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutLiesOverProof
variable {κ : Type} [Fintype κ] [DecidableEq κ] {ικ : κ → Type} [∀ o, Fintype (ικ o)] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] {Φ : Type} [Field Φ] [Algebra O Φ]
omit [Fintype κ] [DecidableEq κ] [∀ o, Fintype (ικ o)] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_support_ratDiv_d39a2115d415 {P W : Ideal (MRing ικ O)} {s h : MRing ικ O} (hW : ratDiv P s h W ≠ 0) :
    W.IsPrime ∧ P ≤ W ∧ _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsRelevant W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutLiesOverProof».«support_ratDiv» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_support_ratDiv_d39a2115d415
