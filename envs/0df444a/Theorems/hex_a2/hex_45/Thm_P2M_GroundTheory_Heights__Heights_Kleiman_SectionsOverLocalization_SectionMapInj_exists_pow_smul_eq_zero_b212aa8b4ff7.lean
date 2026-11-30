-- Prove2me | Theorems.hex_a2.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_pow_smul_eq_zero_b212aa8b4ff7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_pow_smul_eq_zero_b212aa8b4ff7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:46.629135+00:00
-- url     : https://prove2.me/theorems/a245f545-7a04-422e-a9e3-81ea067cb90c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists pow smul eq zero b212aa8b4ff7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Sect
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists pow smul eq zero b212aa8b4ff7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Section Map Inj exists pow smul eq zero b212aa8b4ff7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowSmulEqZero.lean#L39-L42

import Mathlib
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_98.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowSmulEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon IsMGraded)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SectionMapInj
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_pow_smul_eq_zero_b212aa8b4ff7 (c : ∀ k, ι k) {t : MRingOver S ι} (ht : t ∈ cellMon S (chartCell c).1) {y : M}
    (hy : t • y = 0) : ∃ n : ℕ, chartMon S c ^ n • y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SectionMapInj».«exists_pow_smul_eq_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SectionMapInj_exists_pow_smul_eq_zero_b212aa8b4ff7
