-- Prove2me | Theorems.hex_4a.hex_15.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_charOf_mem_eb2b4ec3db58
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_charOf_mem_eb2b4ec3db58
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:42.597034+00:00
-- url     : https://prove2.me/theorems/4a157cab-6d06-5369-b643-591cfe9dea3a
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef char Of mem eb2b4ec3db58: P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef char Of mem eb2b4ec3db58
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef char Of mem eb2b4ec3db58 construction uses the P2 M Ground Theory Heights  Heights For Second Half Kleiman Nef char Of mem eb2b4ec3db58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/KleimanNef.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/KleimanNef.lean#L32-L39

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_charOf_mem_eb2b4ec3db58 (W : Ideal (MRing ι)) : ((charOf W : ℕ) : MRing ι) ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«KleimanNef».«charOf_mem» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_charOf_mem_eb2b4ec3db58
