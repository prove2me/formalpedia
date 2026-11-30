-- Prove2me | Theorems.hex_d7.hex_e0.Thm_GlobalTheory_ThetaValueIdentityCompare_FirstForm_mono
-- name    : GlobalTheory.ThetaValueIdentityCompare.FirstForm.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:22:42.857758+00:00
-- url     : https://prove2.me/theorems/d7e0ab45-d763-5605-8ec4-2086ff86dff1
-- title:
--   First Form: mono
-- statement:
--   The First Form construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L216-L220

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono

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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ThetaValueIdentityCompare.FirstForm.mono {R R' : Comparison₂} (hR : ∀ D T j V io V' i y y', R D T j V io V' i y y' → R' D T j V io V' i y y')
    (hA : FirstForm R) : FirstForm R' := by sorry
