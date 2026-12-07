-- Prove2me | Theorems.hex_95.hex_f3.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_unit_pair
-- name    : GlobalTheory.CompanionTheory.WeilSplit.norm_unit_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:54.821197+00:00
-- url     : https://prove2.me/theorems/95f340ee-dd1d-529b-81bb-c15d102c286f
-- title:
--   Weil Split: norm unit pair
-- statement:
--   The Weil Split construction uses the norm unit pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormUnitPair.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormUnitPair.lean#L32-L33

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open Ad3 Ad3.K
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.WeilSplit.norm_unit_pair (u : Fˣ) : Algebra.norm F (((u : F), ((u⁻¹ : Fˣ) : F)) : F × F) = 1 := by sorry
