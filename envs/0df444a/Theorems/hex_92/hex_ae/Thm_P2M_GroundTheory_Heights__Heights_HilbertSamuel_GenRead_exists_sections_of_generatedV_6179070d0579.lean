-- Prove2me | Theorems.hex_92.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_exists_sections_of_generatedV_6179070d0579
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_exists_sections_of_generatedV_6179070d0579
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:46.728786+00:00
-- url     : https://prove2.me/theorems/92aea74c-bc3f-5958-af16-46e8031a5453
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read exists sections of generated V 6179070d0579: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read exists sections of generated V 6179
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read exists sections of generated V 6179070d0579 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read exists sections of generated V 6179070d0579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L419-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L419-L472

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_exists_sections_of_generatedV_6179070d0579 {n : K → ℤ} (hg : KH.GeneratedV ℚ (KH.genIdeal y) n) :
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → Ω), (∀ j, s j ∈ chartLatQ y n 1) ∧
      ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ v : σ → Ω, (∀ j, v j ∈ chartRingQ y c) ∧
        ∑ j, v j * (s j * ∏ k, y ⟨k, c k⟩ ^ (-n k)) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«exists_sections_of_generatedV» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_exists_sections_of_generatedV_6179070d0579
