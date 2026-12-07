-- Prove2me | Theorems.hex_4a.hex_7c.Thm_GlobalTheory_CompanionTheory_WS_Lat_exists_of_lt
-- name    : GlobalTheory.CompanionTheory.WS.Lat.exists_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:54.535834+00:00
-- url     : https://prove2.me/theorems/4a7cab32-fd6c-5095-9b6c-075bd95620d4
-- title:
--   Lat: exists of lt
-- statement:
--   The Lat construction uses the exists of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanSetEqLatticePreimage.lean#L79-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanSetEqLatticePreimage.lean#L79-L132

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_89.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimage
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Lat
open GlobalTheory.CompanionTheory.WS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.Lat.exists_of_lt (n : ℤ) (x₁ x₂ : F)
    (h21 : normalizedValuation F x₂ ≤ normalizedValuation F x₁)
    (hn : WithZero.exp (-n) < normalizedValuation F x₁) :
    ∃ h : GL (Fin 2) F, spanSet n (x₁, x₂) = rowAct h ⁻¹' Ln F 0 := by sorry
