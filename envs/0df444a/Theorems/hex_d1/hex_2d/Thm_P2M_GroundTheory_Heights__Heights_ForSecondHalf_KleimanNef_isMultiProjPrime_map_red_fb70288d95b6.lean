-- Prove2me | Theorems.hex_d1.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:12:42.677157+00:00
-- url     : https://prove2.me/theorems/d12db1df-4f1d-5ab9-81a1-61447e90fc83
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef is Multi Proj Prime map red fb70288d95b6: P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef is Multi Proj Prime map red fb
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef is Multi Proj Prime map red fb70288d95b6 construction uses the P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef is Multi Proj Prime map red fb70288d95b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/KleimanNef.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/KleimanNef.lean#L19-L28

import Mathlib
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Definitions.hex_6a.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.KleimanNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6 (p : ℕ) {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V)
    (hp : ((p : ℕ) : MRing ι) ∈ V) : IsMultiProjPrime (V.map (red p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«KleimanNef».«isMultiProjPrime_map_red» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6
