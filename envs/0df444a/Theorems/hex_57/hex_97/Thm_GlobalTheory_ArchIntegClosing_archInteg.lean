-- Prove2me | Theorems.hex_57.hex_97.Thm_GlobalTheory_ArchIntegClosing_archInteg
-- name    : GlobalTheory.ArchIntegClosing.archInteg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:30.792829+00:00
-- url     : https://prove2.me/theorems/579768fe-7759-564c-991b-5a124ce7e3dc
-- title:
--   Arch Integ Closing: arch Integ
-- statement:
--   The Arch Integ Closing construction uses the arch Integ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchLogNormChernIntegrableOfPrincipalisation.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchLogNormChernIntegrableOfPrincipalisation.lean#L19-L20

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrable
import Definitions.hex_ce.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormChernIntegrableOfPrincipalisation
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
open GlobalTheory GlobalTheory.ArchIntegClosing

theorem GlobalTheory.ArchIntegClosing.archInteg : GlobalTheory.Published.Principalisation → GlobalTheory.MixHt.ArchInteg := by sorry
