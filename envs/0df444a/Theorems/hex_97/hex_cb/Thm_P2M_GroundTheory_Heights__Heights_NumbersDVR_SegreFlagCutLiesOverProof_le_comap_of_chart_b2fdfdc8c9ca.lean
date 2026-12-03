-- Prove2me | Theorems.hex_97.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_le_comap_of_chart_b2fdfdc8c9ca
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_le_comap_of_chart_b2fdfdc8c9ca
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:46.741765+00:00
-- url     : https://prove2.me/theorems/97cbeb47-71c5-52cf-931c-7a356d2cc5df
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof le comap of chart b2fdfdc8c9ca: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof le comap o
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof le comap of chart b2fdfdc8c9ca construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Lies Over Proof le comap of chart b2fdfdc8c9ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutLiesOver.lean#L17-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutLiesOver.lean#L17-L62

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_le_comap_of_chart_b2fdfdc8c9ca (pt : (Σ o, ικ o) → Φ) {A F : Type*} [CommRing A] [FunLike F A (MRing ικ O)]
    [RingHomClass F A (MRing ικ O)] (ρ : F) (Q : Ideal A) (u : MRing ικ O) (τ : Φ) {cs ch dl dm : κ → ℕ}
    {s h l μ : MRing ικ O} (hs : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog s cs) (hh : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h ch) (hl : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog l dl)
    (hμ : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog μ dm) (hdeg : cs + dm = dl + ch) (hsP : s ∉ pointIdeal O pt)
    (hhP : h ∉ pointIdeal O pt) (hsv : aeval pt s = τ * aeval pt h) (hlv : aeval pt l = τ * aeval pt μ)
    (hsat : ∀ q ∈ Q, ∃ n : ℕ, u ^ n * ρ q ∈ pointIdeal O pt ⊔ Ideal.span {l})
    {W : Ideal (MRing ικ O)} (hμW : μ ∉ W) (huW : ∀ n : ℕ, u ^ n ∉ W)
    (hPW : pointIdeal O pt ≤ W) (hW : ratDiv (pointIdeal O pt) s h W ≠ 0) : Q ≤ W.comap ρ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutLiesOverProof».«le_comap_of_chart» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutLiesOverProof_le_comap_of_chart_b2fdfdc8c9ca
