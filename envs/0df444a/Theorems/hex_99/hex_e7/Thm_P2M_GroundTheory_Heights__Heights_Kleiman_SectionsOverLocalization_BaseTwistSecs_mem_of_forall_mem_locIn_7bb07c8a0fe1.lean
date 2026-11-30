-- Prove2me | Theorems.hex_99.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_mem_of_forall_mem_locIn_7bb07c8a0fe1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_mem_of_forall_mem_locIn_7bb07c8a0fe1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:59.455608+00:00
-- url     : https://prove2.me/theorems/99e73661-bbaf-58e6-847a-4605932c1651
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs mem of forall mem loc In 7bb07c8a0fe1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Bas
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs mem of forall mem loc In 7bb07c8a0fe1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs mem of forall mem loc In 7bb07c8a0fe1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L17-L39

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_77.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06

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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_mem_of_forall_mem_locIn_7bb07c8a0fe1 (B : Subalgebra S Ω) {u : Ω}
    (h : ∀ p : Ideal B, p.IsMaximal → u ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B p) : u ∈ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«BaseTwistSecs».«mem_of_forall_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_mem_of_forall_mem_locIn_7bb07c8a0fe1
