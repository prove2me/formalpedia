-- Prove2me | Theorems.hex_82.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_locIn_1fb89ba25aa0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_locIn_1fb89ba25aa0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:48.691128+00:00
-- url     : https://prove2.me/theorems/829df381-afa6-541a-94da-4bc3a180d6b6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen mem loc In 1fb89ba25aa0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen mem loc In 1fb89ba25aa0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen mem loc In 1fb89ba25aa0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L35-L37

import Mathlib
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
import Definitions.hex_8d.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartOfMemSecOver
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelChangeGen
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_locIn_1fb89ba25aa0 (A : Subalgebra F Ω) (p : Ideal A) [hp : p.IsPrime] (a : A) :
    (a : Ω) ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelChangeGen».«mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_mem_locIn_1fb89ba25aa0
