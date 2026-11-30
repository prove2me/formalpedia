-- Prove2me | Theorems.hex_84.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:46.850125+00:00
-- url     : https://prove2.me/theorems/849db476-3e2f-5eaf-a6d3-a2965da5b70d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block eq f05b7ca208a1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one B
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block eq f05b7ca208a1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block eq f05b7ca208a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L61-L81

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1 {S : Type} [CommRing S] {Ω' : Type} [Field Ω'] [Algebra S Ω'] {N : ℕ}
    (z : Fin (N + 1) → Ω') :
    mIdealOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock z) =
      (Kleiman.primeOf (S := S) z).comap (Kleiman.oneBlock (S := S) (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mIdealOver_oneBlock_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_eq_f05b7ca208a1
