-- Prove2me | Theorems.hex_4f.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundK_span_coe_congr
-- name    : GlobalTheory.CompanionTheory.Ar.CmpBundK.span_coe_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:18:23.165914+00:00
-- url     : https://prove2.me/theorems/4fe1d3ae-682d-5edf-b8af-614e53306a46
-- title:
--   Cmp Bund K: span coe congr
-- statement:
--   The Cmp Bund K construction uses the span coe congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedBundlesMatchModels.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedBundlesMatchModels.lean#L50-L52

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_64.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralAdeleLimitCompatibleIntSystem
import Definitions.hex_52.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeAgree
import Definitions.hex_19.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCodimOneStalkDvrStatement
import Definitions.hex_79.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateDualEqOfOmegaEqStatement
import Definitions.hex_27.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEqStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_2c.hex_12.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LatticeStalkDvrTwistedModels
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_53.hex_fd.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedBundlesMatchModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpBundK
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.CmpBundK.span_coe_congr {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] (R R' : Subring Ω)
    (h : R = R') (T : Set V) : (Submodule.span R T : Set V) = Submodule.span R' T := by sorry
