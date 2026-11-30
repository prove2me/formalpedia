-- Prove2me | Theorems.hex_aa.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:23:41.344559+00:00
-- url     : https://prove2.me/theorems/aa33702f-447b-4e94-9d2e-a0a4cd852e32
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le 30817d1e8ae3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le 30817d1e8ae3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le 30817d1e8ae3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le 30817d1e8ae3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L182-L188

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
variable {Ω : Type} {N m : ℕ}
variable (S : Type) [CommRing S] [Field Ω] [Algebra S Ω]
variable {S}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) {i : Fin (N + 1)} (hi : x i ≠ 0) (j : Fin m)
    (T : Subalgebra S Ω) (hA : Kleiman.chartRing S x (Kleiman.singleChart hi) ≤ T)
    (hs : ∀ b, s b / s j ∈ T) : graphRing S x s i j ≤ T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphRing_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3
