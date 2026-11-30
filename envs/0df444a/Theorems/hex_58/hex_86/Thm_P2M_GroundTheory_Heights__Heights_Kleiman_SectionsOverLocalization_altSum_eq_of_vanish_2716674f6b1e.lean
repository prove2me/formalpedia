-- Prove2me | Theorems.hex_58.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_vanish_2716674f6b1e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_vanish_2716674f6b1e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:38.897768+00:00
-- url     : https://prove2.me/theorems/58866dab-a34a-4b48-8d35-fc9bcc99710d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of vanish 2716674f6b1e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of vanish 27
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of vanish 2716674f6b1e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of vanish 2716674f6b1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FinrankSectionsOverEqH0.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FinrankSectionsOverEqH0.lean#L16-L19

import Mathlib
import Definitions.hex_1d.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_ee.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
import Definitions.hex_11.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestExtra
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_ec.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FinrankSectionsOverEqH0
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
open MvPolynomial Filter
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver cechHc cechZc cechBc quotPart GlobalSectionsComparisonStatement)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_vanish_2716674f6b1e (f : ℕ → ℕ) (B : ℕ) (h : ∀ i, 1 ≤ i → f i = 0) :
    ∑ i ∈ Finset.range (B + 1), (-1 : ℚ) ^ i * (f i : ℚ) = f 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«altSum_eq_of_vanish» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_vanish_2716674f6b1e
