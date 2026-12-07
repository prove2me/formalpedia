-- Prove2me | Theorems.hex_96.hex_dc.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_row_rational_matrix_mul
-- name    : GlobalTheory.CompanionTheory.BottomRowCoordinates.row_rational_matrix_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:22.658588+00:00
-- url     : https://prove2.me/theorems/96dc4400-7180-52c5-9161-6a4695575f62
-- title:
--   Bottom Row Coordinates: row rational matrix mul
-- statement:
--   The Bottom Row Coordinates construction uses the row rational matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L67-L72

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates

theorem GlobalTheory.CompanionTheory.BottomRowCoordinates.row_rational_matrix_mul (ξ : Fin 2 → ℚ) (γ : GL (Fin 2) ℚ) (g : G2) :
    Ad3.R.row ξ (dia2 γ * g) = Ad3.R.row (ξ ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℚ)) g := by sorry
