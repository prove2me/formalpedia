-- Prove2me | Theorems.hex_c5.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ne_zero_of_mIdealOver_le_27410f699c1c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ne_zero_of_mIdealOver_le_27410f699c1c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:36.173102+00:00
-- url     : https://prove2.me/theorems/c571929b-84b7-59a0-af59-72305496d34f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ne zero of m Ideal Over le 27410f699c1c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ne zero of m Idea
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ne zero of m Ideal Over le 27410f699c1c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ne zero of m Ideal Over le 27410f699c1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L11-L19

import Mathlib
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_cb.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartRingBlockVecIff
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ne_zero_of_mIdealOver_le_27410f699c1c {S : Type} [CommRing S] {K : Type} {ι : K → Type} {Ω Ω' : Type} [Field Ω]
    [Field Ω'] [Algebra S Ω] [Algebra S Ω'] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → Ω'}
    (h : mIdealOver S y ≤ mIdealOver S y') (p : Σ k, ι k) (hp : y' p ≠ 0) : y p ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ne_zero_of_mIdealOver_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ne_zero_of_mIdealOver_le_27410f699c1c
