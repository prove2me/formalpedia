-- Prove2me | Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:29.455463+00:00
-- url     : https://prove2.me/theorems/4f1aab84-d712-5c41-ba51-972cb38e3d71
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over base Deg eq 6686f52d8faa: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over base Deg eq 66
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over base Deg eq 6686f52d8faa construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over base Deg eq 6686f52d8faa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L67-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L67-L105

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa (y : (Σ k, ι k) → Ω) (k₀ : K) (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) (m : ℤ) :
    secOver F y (m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) =
      secOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«secOver_baseDeg_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa
