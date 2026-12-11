-- Prove2me | Theorems.hex_63.hex_c9.Thm_P2M_GlobalTheory_SiegelTor_cycBase___447328cb2f7f
-- name    : P2M_GlobalTheory_SiegelTor_cycBase___447328cb2f7f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:16:45.873323+00:00
-- url     : https://prove2.me/theorems/63c93f7a-e6c0-5179-b15e-00a9eb75a1d0
-- title:
--   P2 M Global Theory Siegel Tor cyc Base   447328cb2f7f: P2 M Global Theory Siegel Tor cyc Base   447328cb2f7f
-- statement:
--   The P2 M Global Theory Siegel Tor cyc Base   447328cb2f7f construction uses the P2 M Global Theory Siegel Tor cyc Base   447328cb2f7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/SiegelToroidalIntegral.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/SiegelToroidalIntegral.lean#L37-L37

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

theorem P2M_GlobalTheory_SiegelTor_cycBase___447328cb2f7f {n : ℕ} (hn : n ≠ 0) : ((cycBase hn).ζ : cycAway n) = zetaAway n := by sorry

alias «GlobalTheory».«SiegelTor».«cycBase_ζ» := P2M_GlobalTheory_SiegelTor_cycBase___447328cb2f7f
