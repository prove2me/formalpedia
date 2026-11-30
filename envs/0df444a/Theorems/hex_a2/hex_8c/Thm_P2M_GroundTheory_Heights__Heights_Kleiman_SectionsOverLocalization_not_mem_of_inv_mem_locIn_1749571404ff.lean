-- Prove2me | Theorems.hex_a2.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:30.390756+00:00
-- url     : https://prove2.me/theorems/a28cc55a-9292-57ac-8787-2cfc3c1ffca0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem of inv mem loc In 1749571404ff: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem of inv mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem of inv mem loc In 1749571404ff construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem of inv mem loc In 1749571404ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L18-L28

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff (A : Subalgebra S Ω) (p : Ideal A) (hp : p.IsPrime) (b : A)
    (hb0 : (b : Ω) ≠ 0) (hb : (b : Ω)⁻¹ ∈ locIn A p) : b ∉ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«not_mem_of_inv_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff
