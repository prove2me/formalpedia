-- Prove2me | Theorems.hex_bb.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_mem_locIn_c1ca0a45889e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_mem_locIn_c1ca0a45889e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:31.436189+00:00
-- url     : https://prove2.me/theorems/bbf767d0-e9b9-5ba1-b010-cee4358062a4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen inv mem loc In c1ca0a45889e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen inv mem loc In c1ca0a45889e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Change Gen inv mem loc In c1ca0a45889e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartOfMemSecOver.lean#L39-L41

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_mem_locIn_c1ca0a45889e (A : Subalgebra F Ω) (p : Ideal A) (a : A) (ha : a ∉ p) :
    (a : Ω)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelChangeGen».«inv_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_inv_mem_locIn_c1ca0a45889e
