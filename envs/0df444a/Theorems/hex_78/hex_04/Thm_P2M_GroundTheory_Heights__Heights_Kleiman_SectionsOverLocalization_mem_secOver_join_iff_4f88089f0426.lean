-- Prove2me | Theorems.hex_78.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:31.429991+00:00
-- url     : https://prove2.me/theorems/78044240-4ce2-505f-8c38-e00001a61d6c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over join iff 4f88089f0426: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over join iff
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over join iff 4f88089f0426 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over join iff 4f88089f0426 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L430-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L430-L450

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426 (s : Fin m → Ω) (n : ℤ) (t : Ω) :
    t ∈ secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s))
        (IndefiniteRowSideFullHecke.Kleiman2.pullDeg (graphDeg n)) ↔
      ∀ i' i j, x' i' ≠ 0 → x i ≠ 0 → s j ≠ 0 → t * (x i ^ n * (s j)⁻¹) ∈ joinRing S x' x s i' i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_secOver_join_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_join_iff_4f88089f0426
