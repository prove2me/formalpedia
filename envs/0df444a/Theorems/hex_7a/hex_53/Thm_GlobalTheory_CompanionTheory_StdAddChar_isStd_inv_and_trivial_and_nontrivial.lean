-- Prove2me | Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
-- name    : GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:57.223763+00:00
-- url     : https://prove2.me/theorems/7a53f8d3-1cfd-506b-b65e-8f248397e060
-- title:
--   Std Add Char: is Std inv and trivial and nontrivial
-- statement:
--   The Std Add Char construction uses the is Std inv and trivial and nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsStdInvAndTrivialAndNontrivial.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsStdInvAndTrivialAndNontrivial.lean#L17-L35

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_e0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalFirst
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdAddChar

theorem GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → IsStd χ⁻¹ ∧ (∀ x ∈ 𝒪[F], Circle.coeHom.compAddChar χ x = 1) ∧ ∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ Circle.coeHom.compAddChar χ x ≠ 1 := by sorry
