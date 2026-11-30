-- Prove2me | Theorems.hex_92.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_secs_eq_secOver_b8b29e8184f6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_secs_eq_secOver_b8b29e8184f6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:46.661476+00:00
-- url     : https://prove2.me/theorems/92df7708-2096-554b-8f01-f1727bd91655
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist secs eq sec Over b8b29e8184f6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist secs eq sec Ove
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist secs eq sec Over b8b29e8184f6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist secs eq sec Over b8b29e8184f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L305-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L305-L340

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_secs_eq_secOver_b8b29e8184f6 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (c : ℤ) :
    (Q.twist (Kleiman.twistSys S x c)).secs =
      secOver S (graphVec x s) (graphDeg n + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg baseBlock) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«twist_secs_eq_secOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_secs_eq_secOver_b8b29e8184f6
