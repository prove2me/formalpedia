-- Prove2me | Theorems.hex_d8.hex_b5.Thm_GlobalTheory_Mix_infinite_of_ringHom_complex
-- name    : GlobalTheory.Mix.infinite_of_ringHom_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:09:57.7459+00:00
-- url     : https://prove2.me/theorems/d8b52eca-6c7d-5bae-8bc4-91a7da85ab82
-- title:
--   Mix: infinite of ring Hom complex
-- statement:
--   The Mix construction uses the infinite of ring Hom complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithReciprocityNoCommonDivisorProjective.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithReciprocityNoCommonDivisorProjective.lean#L31-L33

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReciprocityDefectAddBundleSectionStatement
import Definitions.hex_76.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoheightOneNotMemOpenStatement
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothSemipositiveWeightOfGenerated
import Definitions.hex_c7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReciprocitySectionsGeneratedBundlesStatement
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratedTwistSectionNonvanishingFiniteSetStatement
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithReciprocityNoCommonDivisorProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mix

theorem GlobalTheory.Mix.infinite_of_ringHom_complex {F : Type} [Field F] (σ : F →+* ℂ) : Infinite F := by sorry
