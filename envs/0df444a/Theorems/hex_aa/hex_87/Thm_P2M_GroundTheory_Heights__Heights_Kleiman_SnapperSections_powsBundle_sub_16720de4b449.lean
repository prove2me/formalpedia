-- Prove2me | Theorems.hex_aa.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperSections_powsBundle_sub_16720de4b449
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SnapperSections_powsBundle_sub_16720de4b449
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:09:55.125412+00:00
-- url     : https://prove2.me/theorems/aa87ee99-67d7-4b45-86dd-74fc98a11e91
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Snapper Sections pows Bundle sub 16720de4b449: P2 M Ground Theory Heights  Heights Kleiman Snapper Sections pows Bundle sub 16720de4b449
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Snapper Sections pows Bundle sub 16720de4b449 construction uses the P2 M Ground Theory Heights  Heights Kleiman Snapper Sections pows Bundle sub 16720de4b449 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSnapperSection.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSnapperSection.lean#L46-L52

import Mathlib
import Definitions.hex_ba.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperSectionSt
import Definitions.hex_ee.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperQuotAddSt
import Definitions.hex_a4.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperQuotDevissageSt
import Definitions.hex_e4.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MulQuotEqSt
import Definitions.hex_da.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionNonvanishSt
import Definitions.hex_26.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionMulInjSt
import Definitions.hex_da.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperSectionObj
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_58.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapper
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_96.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutZeroNotLe
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_2a.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SnapperSections
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SnapperSections_powsBundle_sub_16720de4b449 (F : LineBundle k x) : ∀ (t : ℕ) (L : Fin t → LineBundle k x) (n : Fin t → ℕ)
    (I : Chart x), (powsBundle F t L n).sub I = F.sub I * ∏ j, (L j).sub I ^ n j
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SnapperSections».«powsBundle_sub» := P2M_GroundTheory_Heights__Heights_Kleiman_SnapperSections_powsBundle_sub_16720de4b449
