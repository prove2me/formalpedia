-- Prove2me | Theorems.hex_67.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_baseDeg_eq_c6c9f4879463
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_baseDeg_eq_c6c9f4879463
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:13:59.688951+00:00
-- url     : https://prove2.me/theorems/67f4cbc7-694d-4e85-8aae-b46646e73de1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over base Deg eq c6c9f4879463: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Tw
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over base Deg eq c6c9f4879463 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over base Deg eq c6c9f4879463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L111-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L111-L153

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa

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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_baseDeg_eq_c6c9f4879463 (y : (Σ k, ι k) → Ω) (k₀ : K) (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (m : ℤ) :
    secOver S y (m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) =
      secOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«BaseTwistSecs».«secOver_baseDeg_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_baseDeg_eq_c6c9f4879463
