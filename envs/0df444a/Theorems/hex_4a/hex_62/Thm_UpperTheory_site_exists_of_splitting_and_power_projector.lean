-- Prove2me | Theorems.hex_4a.hex_62.Thm_UpperTheory_site_exists_of_splitting_and_power_projector
-- name    : UpperTheory.site_exists_of_splitting_and_power_projector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:34.001633+00:00
-- url     : https://prove2.me/theorems/4a62ada8-78d5-57cc-820c-de420786df91
-- title:
--   Upper Theory: site exists of splitting and power projector
-- statement:
--   The Upper Theory construction uses the site exists of splitting and power projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SiteExistsOfSplittingAndPowerProjector.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SiteExistsOfSplittingAndPowerProjector.lean#L11-L38

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_e7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverCompFiniteStatement
import Definitions.hex_ae.hex_a7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SiteExistsOfSplittingAndPowerProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open UpperTheory.Gal.Int.Geo

theorem UpperTheory.site_exists_of_splitting_and_power_projector :
    MIn → SplitQ → BaseEx → PowProj → SiteEx := by sorry
