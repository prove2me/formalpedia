-- Prove2me | Theorems.hex_d5.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:04.240126+00:00
-- url     : https://prove2.me/theorems/d5fc1c39-59fc-59b8-be44-6db9676ca7b1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization block Ring between 6bd553b7c6f9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization block Ring between 6bd553
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization block Ring between 6bd553b7c6f9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization block Ring between 6bd553b7c6f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdNotMemPrimeOfForall.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdNotMemPrimeOfForall.lean#L28-L49

import Mathlib
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9 (y : (Σ k, ι k) → Ω) (k₀ : K) (j : ι k₀) (c : ∀ k, ι k) (hcj : c k₀ = j)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : ∀ k, ι k → Ω)
    (hw : ∀ k a b, y ⟨k, a⟩ * w k b ∈
      chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j))
    (b : ∀ k, ι k) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j) ≤ chartRingOver S y c ∧
      chartRingOver S y c ≤ powMulMem _ (∏ k, y ⟨k, c k⟩ * w k (b k)) (prod_mem fun k _ => hw k (c k) (b k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«blockRing_between» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_blockRing_between_6bd553b7c6f9
