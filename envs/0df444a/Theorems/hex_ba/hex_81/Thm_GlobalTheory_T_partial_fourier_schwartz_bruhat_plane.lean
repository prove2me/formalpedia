-- Prove2me | Theorems.hex_ba.hex_81.Thm_GlobalTheory_T_partial_fourier_schwartz_bruhat_plane
-- name    : GlobalTheory.T.partial_fourier_schwartz_bruhat_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:55.208258+00:00
-- url     : https://prove2.me/theorems/ba8153f2-04b6-5108-bdd9-1eab454714f2
-- title:
--   T: partial fourier schwartz bruhat plane
-- statement:
--   The T construction uses the partial fourier schwartz bruhat plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierSchwartzBruhatPlaneStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierSchwartzBruhatPlaneStatement.lean#L14-L15

import Mathlib
import Definitions.hex_7b.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierSchwartzBruhatPlane
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_91.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierSchwartzBruhatPlaneStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partial_fourier_schwartz_bruhat_plane : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ Φ : F × F → ℂ, GlobalTheory.CompanionTheory.WS.IsSB Φ → GlobalTheory.CompanionTheory.WS.IsSB (GlobalTheory.CompanionTheory.WS.pF χ Φ) := by sorry
