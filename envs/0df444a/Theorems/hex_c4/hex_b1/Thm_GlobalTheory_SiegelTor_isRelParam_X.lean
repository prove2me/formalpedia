-- Prove2me | Theorems.hex_c4.hex_b1.Thm_GlobalTheory_SiegelTor_isRelParam_X
-- name    : GlobalTheory.SiegelTor.isRelParam_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:24:50.423014+00:00
-- url     : https://prove2.me/theorems/c4b1e396-f953-515e-bc0f-c76624caad25
-- title:
--   Siegel Tor: is Rel Param X
-- statement:
--   The Siegel Tor construction uses the is Rel Param X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/SiegelToroidalIntegral.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/SiegelToroidalIntegral.lean#L55-L78

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTor
variable {o R : Type} [CommRing o] [CommRing R] [IsLocalRing R] {m : ℕ}

theorem GlobalTheory.SiegelTor.isRelParam_X (o : Type) [CommRing o] [IsLocalRing o] :
    IsRelParam (PowerSeries.C (R := o)) ![(PowerSeries.X : PowerSeries o)] := by sorry
