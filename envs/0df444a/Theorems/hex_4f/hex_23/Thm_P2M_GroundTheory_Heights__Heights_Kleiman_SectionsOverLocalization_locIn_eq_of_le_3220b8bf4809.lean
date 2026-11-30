-- Prove2me | Theorems.hex_4f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:24:51.438651+00:00
-- url     : https://prove2.me/theorems/4f231708-5ae4-5534-a4d0-4d43af6dba5a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le 3220b8bf4809: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le 3220b8bf4809
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le 3220b8bf4809 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In eq of le 3220b8bf4809 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L17-L48

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809 (A R : Subalgebra S Ω) (h : A ≤ R) (P : Ideal R) [hP : P.IsPrime]
    (hR : ∀ r : R, ∃ s : A, Subalgebra.inclusion h s ∉ P ∧ (r : Ω) * s ∈ A) :
    locIn R P = locIn A (P.comap (Subalgebra.inclusion h)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locIn_eq_of_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
