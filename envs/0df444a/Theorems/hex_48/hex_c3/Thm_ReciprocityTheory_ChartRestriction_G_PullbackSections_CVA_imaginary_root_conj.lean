-- Prove2me | Theorems.hex_48.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_imaginary_root_conj
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.imaginary_root_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:11.04415+00:00
-- url     : https://prove2.me/theorems/48c343be-7f8b-599b-aa7a-ce69e6901237
-- title:
--   CVA: imaginary root conj
-- statement:
--   The CVA construction uses the imaginary root conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L18-L32

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.imaginary_root_conj : conj H.rt0 = -H.rt0 := by sorry
