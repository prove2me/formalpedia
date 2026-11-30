-- Prove2me | Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_surjectiveOnStalks_spMap
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.surjectiveOnStalks_spMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:34:56.407923+00:00
-- url     : https://prove2.me/theorems/74458999-2a75-5efb-99fe-1abc174887e8
-- title:
--   Perm Cpt: surjective On Stalks sp Map
-- statement:
--   The Perm Cpt construction uses the surjective On Stalks sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L18-L27

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.surjectiveOnStalks_spMap {O F : Type} [CommRing O] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (β : O →+* F) (h : Mono (spMap β)) : SurjectiveOnStalks (spMap β) := by sorry
