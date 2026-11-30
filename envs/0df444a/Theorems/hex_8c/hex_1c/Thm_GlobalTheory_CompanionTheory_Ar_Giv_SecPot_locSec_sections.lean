-- Prove2me | Theorems.hex_8c.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_SecPot_locSec_sections
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.SecPot.locSec_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:35.952217+00:00
-- url     : https://prove2.me/theorems/8c1c4c8e-dc8a-56a7-b6ce-0e490caa403c
-- title:
--   Sec Pot: loc Sec sections
-- statement:
--   The Sec Pot construction uses the loc Sec sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicSectionOfPotential.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicSectionOfPotential.lean#L47-L50

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_87.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
open GlobalTheory.CompanionTheory.Ar.Giv.SecPot
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.SecPot.locSec_sections (M : CxModel P d) (x : M.Xc) :
    LocSec M (M.sections x).choose (M.sections x).choose_spec.2.2.choose := by sorry
