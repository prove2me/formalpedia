-- Prove2me | Theorems.hex_ca.hex_63.Thm_GlobalTheory_CompanionTheory_WS_Decomp_exists_periodic
-- name    : GlobalTheory.CompanionTheory.WS.Decomp.exists_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:09.095127+00:00
-- url     : https://prove2.me/theorems/ca6392da-28c7-5ddb-98ae-044c6363780c
-- title:
--   Decomp: exists periodic
-- statement:
--   The Decomp construction uses the exists periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatPlaneCosetSpan.lean#L43-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatPlaneCosetSpan.lean#L43-L78

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_b8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneCosetSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Decomp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.Decomp.exists_periodic {Ψ : F × F → ℂ} (hl : IsLocallyConstant Ψ) (hc : HasCompactSupport Ψ) :
    ∃ n : ℤ, ∀ y, ∀ h ∈ Ln F n, Ψ (y + h) = Ψ y := by sorry
