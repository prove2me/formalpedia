-- Prove2me | Theorems.hex_b8.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_lineBundle_twist_vanish_9d9b43bb1d62
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_lineBundle_twist_vanish_9d9b43bb1d62
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:36:24.882715+00:00
-- url     : https://prove2.me/theorems/b852441e-23f2-553d-9423-b56acd4a628a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization line Bundle twist vanish 9d9b43bb1d62: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization line Bundle twist v
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization line Bundle twist vanish 9d9b43bb1d62 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization line Bundle twist vanish 9d9b43bb1d62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/LineBundleTwistVanish.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/LineBundleTwistVanish.lean#L20-L30

import Mathlib
import Definitions.hex_11.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestExtra
import Definitions.hex_7c.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherAlt
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_5c.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistVanishAll
import Definitions.hex_91.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistSplit
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_95.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMore
import Definitions.hex_f5.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecMul
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_48.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LineBundleTwistVanish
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart mIdealOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_lineBundle_twist_vanish_9d9b43bb1d62 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {N : ℕ}
    {x : Fin (N + 1) → Ω} (Q : Kleiman.LineBundle F x) :
    ∃ c₀ : ℤ, ∀ (i : ℕ) (c : ℤ), 1 ≤ i → c₀ ≤ c →
      Subsingleton ((Q.twist (Kleiman.twistSys F x c)).H i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«lineBundle_twist_vanish» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_lineBundle_twist_vanish_9d9b43bb1d62
