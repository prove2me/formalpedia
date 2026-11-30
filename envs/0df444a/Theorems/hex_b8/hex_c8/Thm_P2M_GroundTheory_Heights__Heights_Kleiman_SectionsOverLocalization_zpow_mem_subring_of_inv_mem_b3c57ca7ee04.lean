-- Prove2me | Theorems.hex_b8.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_zpow_mem_subring_of_inv_mem_b3c57ca7ee04
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_zpow_mem_subring_of_inv_mem_b3c57ca7ee04
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:29.805148+00:00
-- url     : https://prove2.me/theorems/b8c818bb-413f-5247-8c30-13f7befd048a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization zpow mem subring of inv mem b3c57ca7ee04: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization zpow mem subring
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization zpow mem subring of inv mem b3c57ca7ee04 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization zpow mem subring of inv mem b3c57ca7ee04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L62-L65

import Mathlib
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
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
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_zpow_mem_subring_of_inv_mem_b3c57ca7ee04 (z : Subring Ω) {r : Ω} (hr : r ∈ z) (hr' : r⁻¹ ∈ z) (m : ℤ) : r ^ m ∈ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«zpow_mem_subring_of_inv_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_zpow_mem_subring_of_inv_mem_b3c57ca7ee04
