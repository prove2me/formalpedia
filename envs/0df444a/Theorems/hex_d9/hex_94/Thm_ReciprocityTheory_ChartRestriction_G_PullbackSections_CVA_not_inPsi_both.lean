-- Prove2me | Theorems.hex_d9.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_not_inPsi_both
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.not_inPsi_both
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:35.242871+00:00
-- url     : https://prove2.me/theorems/d994e219-d7c8-52bb-b032-ea1e1343ed65
-- title:
--   CVA: not in Psi both
-- statement:
--   The CVA construction uses the not in Psi both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L62-L69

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.not_inPsi_both (τ : E →+* ℂ) : ¬ (InPsi H τ ∧ InPsi H (ComplexEmbedding.conjugate τ)) := by sorry
