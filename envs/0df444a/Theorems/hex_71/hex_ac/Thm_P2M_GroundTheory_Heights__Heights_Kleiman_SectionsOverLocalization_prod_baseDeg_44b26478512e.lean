-- Prove2me | Theorems.hex_71.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_baseDeg_44b26478512e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_baseDeg_44b26478512e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:27.681125+00:00
-- url     : https://prove2.me/theorems/71ac96a8-8761-5d6d-b8c9-0b26f67d5498
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod base Deg 44b26478512e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod base Deg 44b26478512e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod base Deg 44b26478512e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod base Deg 44b26478512e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L54-L60

import Mathlib
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_baseDeg_44b26478512e (y : (Σ k, ι k) → Ω) (k₀ : K) (c : ∀ k, ι k) (m : ℤ) :
    (∏ k, y ⟨k, c k⟩ ^ (-(m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k)) = y ⟨k₀, c k₀⟩ ^ (-m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_baseDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_baseDeg_44b26478512e
