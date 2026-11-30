-- Prove2me | Theorems.hex_a7.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:44.590212+00:00
-- url     : https://prove2.me/theorems/a7309c87-dd27-5f20-9100-fabd917cc005
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of loc ac79ec87c94e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of loc ac79ec87
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of loc ac79ec87c94e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of loc ac79ec87c94e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L131-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L131-L187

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
variable {N N' : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e (A : Subalgebra S Ω) (x : Fin (N + 1) → Ω)
    (h : ∀ P : Ideal A, P.IsPrime → ∃ i, x i ≠ 0 ∧ ∀ a, x a / x i ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A P) :
    ∃ Q' : Submodule A Ω, Submodule.span A (Set.range x) * Q' = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_inv_of_loc» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e
