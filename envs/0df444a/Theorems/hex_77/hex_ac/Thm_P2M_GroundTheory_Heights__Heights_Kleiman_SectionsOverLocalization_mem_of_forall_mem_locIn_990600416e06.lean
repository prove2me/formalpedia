-- Prove2me | Theorems.hex_77.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:27.074413+00:00
-- url     : https://prove2.me/theorems/77ac2310-ee28-5b0b-bb8d-a9fee5c38f72
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall mem loc In 990600416e06: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall mem l
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall mem loc In 990600416e06 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall mem loc In 990600416e06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubringOfInvMem.lean#L19-L41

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06 (B : Subalgebra F Ω) {u : Ω}
    (h : ∀ p : Ideal B, p.IsMaximal → u ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B p) : u ∈ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_of_forall_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06
