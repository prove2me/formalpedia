-- Prove2me | Theorems.hex_8c.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:32.530335+00:00
-- url     : https://prove2.me/theorems/8c499ef8-13cd-54d4-ba67-af10e6b9b4f7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem m Ideal Over iff 242511b4a22d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem m Ideal Over iff 24
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem m Ideal Over iff 242511b4a22d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem m Ideal Over iff 242511b4a22d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemMIdealOverIff.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemMIdealOverIff.lean#L33-L43

import Mathlib
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d (y : (Σ k, ι k) → Ω) (f : MvPolynomial (Σ k, ι k) S) :
    f ∈ mIdealOver S y ↔
      ∀ b : K → ℕ, aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_mIdealOver_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
